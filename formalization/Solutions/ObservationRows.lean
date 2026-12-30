module
public import Solutions.ObservationLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior action with two lower bounds on scaled pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {D : MeanTrace.Weight}

theorem same_side (r x : ℝ) : MeanTrace.signedCost r r x = |x| * r := by
  unfold MeanTrace.signedCost
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,zero_mul,add_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_mul,zero_add]

theorem Family.rows (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : p ≤ TrialFlow.project d f w * reach f)
    (hr : ∀ y ∈ Ico 0 (f.z sLow), q ≤ press f w y * reach f)
    (ht : ∀ y ∈ Ico 0 (f.z sLow),
      Allows H X C (ShareBound.average (p*B y) (q*B y)) (D.eval y)) :
    MeanTrace.Rows d f w D D 0 := by
  intro y hy
  have hm := short (hf.level low_band) hy
  have hb := (B_pos (levels_open hm)).le
  rw [same_side,zero_mul,add_zero]
  refine h.oriented hf hw hm (project_pos hf hw) (press_pos hf hw hm)
    (mul_nonneg hp hb) (mul_nonneg hq hb) ?_ ?_ (ht y hy)
  · exact (mul_le_mul_of_nonneg_right hl hb).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (hr y hy) hb).trans_eq (by ring)

theorem Family.at_level (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
    (hy : y ∈ levels) (hl : 0 < p) (hu : 0 ≤ u) (hu' : u ≤ p * reach f)
    (hs : Allows H X C (ShareBound.average (u*B y) (u*B y)) V) :
    |(TrialFlow.trial d f w).response p y| ≤ V * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,hn,h₁,h₂⟩ := h.pair
  have hi := Ni_nonneg d f w
  have h₀ := mul_nonneg h.gap hi
  have hj := signed hf hw h₁ h₂ h.positive h.extent h₀ ((le_abs_self _).trans h.error)
    h₀ ((neg_le_abs _).trans h.error) hy hl
  have hb := (B_pos (levels_open hy)).le
  have hm := mul_nonneg hu hb
  have ht : u*B y ≤ p*B y*reach f := (mul_le_mul_of_nonneg_right hu' hb).trans_eq (by ring)
  have he := ShareBound.mono hm hm ht ht
  exact abs_le'.mpr ⟨hj.1.trans ((upper_mono _ _ _ _ _ he).trans (hs hi hn)),
    hj.2.trans ((upper_mono _ _ _ _ _ he).trans (hs hi ((add_comm _ _).le.trans hn)))⟩

end ObservationRate

end PeriodicFronts
