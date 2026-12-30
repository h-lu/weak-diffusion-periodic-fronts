module
public import Solutions.EndWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single integrable majorant for the two interior response estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Distant d f w T)
include h

theorem Distant.density_response (hp : 0 < p) (hp' : T^8 ≤ 20*p) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ density T y * (TrialFlow.trial d f w).Ni := by
  have ht := h.pos
  have hn := sub_pos.mpr hy.2
  have hM : 0 ≤ T^6*(1-y) := by positivity
  have ha : 0 < 1+T^6*(1-y) := by positivity
  have hi := TraceCost.Ni_nonneg d f w
  rw [density,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul]
  rcases le_or_gt (T^2/(1-y)) p with he|he
  · exact (h.weighted_high hy he).trans (by linarith only [hi])
  have hh := mul_le_mul_of_nonneg_left he.le hM
  rw [threshold_mul hy.2] at hh
  have hu := le_of_mul_le_mul_right (hh.trans hp') hp
  exact (h.weighted_low hy hp).trans (mul_le_mul_of_nonneg_right (by linarith only [hu]) hi)

theorem Distant.density_row (hy : y ∈ levels) :
    |firstRow d f w y| ≤ density T y *
      (|press f w y - project d f w| * (TrialFlow.trial d f w).Ni) := by
  have ht := h.pos
  have hn := sub_pos.mpr hy.2
  have ha : 0 < 1+T^6*(1-y) := by positivity
  have hc : ContinuousOn (fun p => (TrialFlow.trial d f w).response p y) (Ioi 0) :=
    response_actual h.valid h.speed continuousOn_id continuousOn_const
      (fun _ hp => hp) (fun _ _ => hy)
  have hs := (threshold_mul hy.2 T).trans_le
    (h.value.symm.trans_le h.toRegime.project_bounds.1)
  have he := oriented_split (continuousOn_const.mul hc)
    (project_pos h.valid h.speed) (press_pos h.valid h.speed hy)
    (by positivity : 0 < T^2/(1-y)) (by positivity : 0 ≤ T^6*(1-y))
    (TraceCost.Ni_nonneg d f w) hs (fun _ hp => h.weighted_low hy hp)
    (fun _ hp => h.weighted_high hy hp)
  simp only [Pi.mul_apply] at he
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_pos ha] at he
  rw [firstRow,density,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [he]

theorem Distant.row_bound (hy : y ∈ Ico 0 (f.z sLow)) :
    |firstRow d f w y| ≤ density T y * (T^4 * (TrialFlow.trial d f w).Ni^2) := by
  have hl := TrialFlow.short (h.valid.level low_band) hy
  have he := projection_step h.valid h.speed h.regular (Ico_subset_Icc_self hy)
  rw [h.root] at he
  exact (h.density_row hl).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right he (TraceCost.Ni_nonneg d f w)).trans_eq (by ring))
    (density_positive T hl.2.le).le)

end EndGap

end PeriodicFronts
