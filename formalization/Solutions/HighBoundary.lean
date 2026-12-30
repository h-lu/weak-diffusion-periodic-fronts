module
public import Solutions.HighRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Edge and tail control at fixed outer radius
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
variable {J L : ℝ}

variable (h : Zone d f w)
include h

theorem Zone.second (hc : capLength d ≤ ρ) (hr : 1-f.z sLow ≤ ρ/2)
    (hl : 0 ≤ L) (hh : distance (f.z sLow)/4+1/60 ≤ L^2) :
    2*(TrialFlow.trial d f w).second ≤ 798/1000*L*ρ*(TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨x,hx,he⟩ := (project_spec (d := d) h.valid h.speed).1
  have ht := CutCost.second_size h.near h.valid h.speed h.regular hx he
  have h₁ : 2*TraceCost.ceiling f ≤ 2*(798/1000) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le
  have h₂ := sqrt_le_iff.mpr ⟨hl,(h.sharp hx).trans hh⟩
  have h₃ := max_le hr (div_le_div_of_nonneg_right hc two_pos.le)
  have hz := sub_nonneg.mpr (h.valid.level low_band).2.le
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (mul_le_mul (mul_le_mul h₁ h₂ (sqrt_nonneg _) (by norm_num))
    h₃ (hz.trans (le_max_left _ _)) (by positivity)).trans_eq (by ring)

omit h in
theorem tail (hs : Recur.Peak d w G) (hc : capLength d ≤ ρ) (ht : 0 ≤ T)
    (hu : ρ*(113+119*ρ) ≤ 8*T^2) : CutCost.tailNorm d (G 0) w ≤ T := by
  have hp := (cap_spec hs.near).1.1
  have hr := hp.trans_le hc
  have hi := mul_le_mul hc (show 113+119*capLength d ≤ 113+119*ρ by linarith only [hc])
    (by positivity) hr.le
  apply le_of_sq_le_sq _ ht
  linarith only [WidthBound.tail_square hs.near hs.speed hs.occurs 0,hi,hu]

theorem Zone.budget : 9997/10000 ≤ EdgeGain.budget d := by
  rw [EdgeGain.budget]
  linarith only [h.rho]

end HighZone

end PeriodicFronts
