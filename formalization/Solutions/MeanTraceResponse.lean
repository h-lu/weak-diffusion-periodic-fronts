module
public import Solutions.MeanTraceTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing the spatial weights against trial responses
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open TrialFlow TraceCost CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable {D E : Weight}

theorem signed_mul (ha : r ≤ (a+k)*T) (hb : -r ≤ (b+k)*T) (x : ℝ) :
    x*r ≤ (signedCost a b x + k*|x|)*T := by
  unfold signedCost
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]
    linarith only [mul_le_mul_of_nonneg_left ha hx]
  rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx]
  linarith only [mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hx)]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem test_rows (h : ∀ y ∈ Ico 0 (f.z sLow),
    ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w y), 0 < p →
      let v := (TrialFlow.trial d f w).response p y
      let c := k * JointMass.charge f w (TrialFlow.project d f w) y
      v ≤ (D.eval y+c) * (TrialFlow.trial d f w).Ni ∧
      -v ≤ (E.eval y+c) * (TrialFlow.trial d f w).Ni) :
    Rows d f w D E k := by
  intro y hy
  have hh := short (hf.level low_band) hy
  obtain ⟨p,hp,he⟩ := row_mean hf hw hh
  obtain ⟨h₁,h₂⟩ := h y hy p hp (pos_interval (project_pos hf hw) (press_pos hf hw hh) hp)
  rw [he,JointMass.traffic,mul_comm |press f w y - TrialFlow.project d f w|,← mul_assoc k]
  exact signed_mul h₁ h₂ _

theorem test_edge (hn : Near d)
    (h : ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w (f.z sLow)), 0 < p →
      let v := change d f w p (f.z sLow)
      v ≤ (D.edge+u) * (TrialFlow.trial d f w).Ni ∧
      -v ≤ (E.edge+u) * (TrialFlow.trial d f w).Ni) : Edge d f w D E u := by
  obtain ⟨p,hp,h₀,he⟩ := second_mean hn hf hw
  unfold Edge
  rw [he]
  exact signed_mul (h p hp h₀).1 (h p hp h₀).2 _

theorem edge_of_total (hn : Near d) (hr : Regular f w)
    (h : ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w (f.z sLow)), 0 < p →
      totalChange d f w p (f.z sLow) * ceiling f ≤ min D.edge E.edge + u) :
    Edge d f w D E u := by
  apply test_edge hf hw hn
  intro p hp h₀
  have ha := change_bound hn hf hw hr h₀ (left_mem_Icc.mpr (hf.level low_band).2.le)
  rw [← mul_assoc] at ha
  have he := ha.trans (mul_le_mul_of_nonneg_right (h p hp h₀) (Ni_nonneg d f w))
  exact ⟨((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_right
    (add_le_add (min_le_left _ _) le_rfl) (Ni_nonneg d f w)),
    ((neg_le_abs _).trans he).trans (mul_le_mul_of_nonneg_right
    (add_le_add (min_le_right _ _) le_rfl) (Ni_nonneg d f w))⟩

end MeanTrace

end PeriodicFronts
