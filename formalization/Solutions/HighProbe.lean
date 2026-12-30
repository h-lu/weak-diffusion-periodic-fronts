module
public import Solutions.HighBelow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A displacement dependent trial point in the interior mass bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def probe (s : ℝ) := 1-1/(261/250*s)

theorem probe_mem (hs : 8 ≤ s) : probe s ∈ levels := by
  have hh : 1 ≤ 261/250*s := by linarith only [hs]
  have hf := zero_lt_one.trans_le hh
  exact ⟨sub_nonneg.mpr ((div_le_one hf).mpr hh),sub_lt_self _ (one_div_pos.mpr hf)⟩

theorem probe_distance (hs : 8 ≤ s) :
    2*distance (probe s) ≤ log (261/125*s) := by
  have hy := probe_mem hs
  have hp := sub_pos.mpr hy.2
  have hq := add_pos_of_pos_of_nonneg one_pos hy.1
  rw [Reset.distance_log hy,mul_div_cancel₀ _ (by norm_num),← log_div hq.ne' hp.ne']
  apply log_le_log (div_pos hq hp)
  rw [div_le_iff₀ hp]
  have hh : 261/125*s*(1-probe s) = 2 := by
    rw [probe,sub_sub_cancel]
    have he : 0 < s := by linarith only [hs]
    field_simp
    <;> ring
  linarith only [hh,hy.2]

theorem probe_price (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hs : 8 ≤ s) (he : p*Sweep.reach f ≤ s) (hy : y ∈ levels) :
    MassDistance.defect f w p y ≤ (log (261/125*s)+1)/2 := by
  have hm := probe_mem hs
  rcases le_total y (probe s) with hx|hx
  · rw [MassDistance.defect]
    have hi : 0 ≤ content f w p y := by
      rw [content_pos_side _ _ _ hy.1]
      exact setIntegral_nonneg measurableSet_Ico (fun _ ht =>
        (velocity_pos hf hw (levels_open (TrialFlow.short hy ht)) hp).le)
    linarith only [probe_distance hs,Reset.distance_inc.monotoneOn hy hm hx,mul_nonneg hp.le hi]
  have hu := MassDistance.remainder hf hw hm hy hx hp
  have ht : p*JointMass.tariff f ≤ 261/500*s := by
    unfold JointMass.tariff
    linarith only [he,mul_pos hp (Sweep.reach_pos hf)]
  have hl : (1-probe s)*(261/500*s) = 1/2 := by
    rw [probe,sub_sub_cancel]
    have hs' : 0 < s := by linarith only [hs]
    field_simp
    <;> ring
  linarith only [probe_distance hs,hu,hl,
    mul_le_mul_of_nonneg_right (sub_le_sub_left hx 1)
      (by linarith only [hs] : 0 ≤ 261/500*s),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hy.2.le (by linarith only [hs] : 0 ≤ 261/500*s)]

end HighZone

end PeriodicFronts
