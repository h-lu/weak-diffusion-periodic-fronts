module
public import Solutions.RationalSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A spatial integral independent of the two pressures above a common floor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Caps d f w a c)
include h

theorem Caps.primitive_bound (hp : 0 < p) (hk : 0 < k)
    (hs : k ≤ p*reach f) (ht : 0 < t) (hb : budget a c t ≤ k*u) :
    let b := TrialFlow.trial d f w
    |b.primitive p 1| ≤ u * b.Ni := by
  have hz := hf.level low_band
  have hi := CutCost.end_mem hn hf hw hp
  have hc := CutCost.continuous_cut (CutCost.widthEnd d f w p)
    (response_space hf hw hp)
  have hj := (edge_int a c hk.le).mul_const (TrialFlow.trial d f w).Ni
  have hi₀ := TraceCost.Ni_nonneg d f w
  dsimp only
  rw [CutCost.apply_primitive hf hw hp (right_mem_Icc.mpr hz.2.le),
    CutCost.applyCut,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  apply (abs_integral_le_integral_abs).trans
  refine (setIntegral_mono_on ((hc.integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self).abs hj measurableSet_Ico ?_).trans ?_
  · intro x hx
    have hw₁ := cutWeight_mem hi.1 hx.2.le
    rw [abs_mul,abs_of_nonneg hw₁.1,← response_eq hf hw hx hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw₁.2).trans (h.edge_bound hf hp hk.le hs hx)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left
    ((edge_total h.flat h.rate hk ht).trans hb) hk) hi₀


theorem Caps.third (hk : 0 < k) (hp : k ≤ TrialFlow.project d f w*reach f)
    (hq : k ≤ center d f w*reach f) (ht : 0 < t) (hb : budget a c t ≤ k*u) :
    let b := TrialFlow.trial d f w
    |b.third| ≤ |TrialFlow.project d f w-center d f w| * (u*b.Ni) := by
  obtain ⟨p,hi,h₀,he⟩ := CutCost.third_mean hn hf hw
  have hs : k ≤ p*reach f := by
    rcases le_total (center d f w) (TrialFlow.project d f w) with hq'|hp'
    · rw [uIcc_of_le hq'] at hi
      exact hq.trans (mul_le_mul_of_nonneg_right hi.1 (reach_pos hf).le)
    rw [uIcc_comm,uIcc_of_le hp'] at hi
    exact hp.trans (mul_le_mul_of_nonneg_right hi.1 (reach_pos hf).le)
  dsimp only
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.primitive_bound hn hf hw h₀ hk hs ht hb) (abs_nonneg _)

end RationalResponse

end PeriodicFronts
