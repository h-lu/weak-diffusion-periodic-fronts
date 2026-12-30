module
public import Solutions.TrialContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure inverse with the spatial degeneracy removed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


/-- This is B times the trial velocity when b = B y. -/
def inverse (f : Shape) (w : ℝ → ℝ) (b : ℝ) :=
  Function.invFunOn (mean f w b) (Ioi 0)

def velocity (f : Shape) (w : ℝ → ℝ) (y p : ℝ) := inverse f w (B y) p / B y

def low (f : Shape) (y : ℝ) := f.vel sLow y / width
def press (f : Shape) (w : ℝ → ℝ) (y : ℝ) := width * f.mean w y

theorem B_closed (hx : x ∈ Icc (-1:ℝ) 1) : B x ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold B; nlinarith only [hx.1,hx.2],B_le_one x⟩

theorem B_mem (hx : x ∈ openLevels) : B x ∈ Icc (0:ℝ) 1 :=
  ⟨(B_pos hx).le,B_le_one x⟩

theorem velocity_neg (f : Shape) (w : ℝ → ℝ) (x p : ℝ) :
    velocity f w (-x) p = velocity f w x p := by
  simp only [velocity,B,neg_sq]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem solve (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    0 < inverse f w b p ∧ mean f w b (inverse f w b p) = p :=
  Function.invFunOn_pos (f := mean f w b) (s := Ioi (0:ℝ)) (b := p) (root hf hw hb hp).exists

theorem recover (hb : b ∈ Icc (0:ℝ) 1) (hv : 0 < v) :
    inverse f w b (mean f w b v) = v :=
  (mean_anti hf hw hb.1).injOn.leftInvOn_invFunOn hv

theorem inv_bounds (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    1 / p - b * disp f sHigh ≤ inverse f w b p ∧ inverse f w b p ≤ 1/p := by
  obtain ⟨ha,he⟩ := solve hf hw hb hp
  obtain ⟨hl,hr⟩ := mean_bounds hf hw hb.1 ha
  rw [he] at hl hr
  have hc := denom_pos hf hb.1 ha high_band
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hc).mp hl
  rw [le_div_iff₀ hp,mul_comm]
  exact (le_div_iff₀ ha).mp hr

theorem inv_zero (hp : 0 < p) : inverse f w 0 p = 1/p := by
  simpa only [zero_mul,sub_zero,← le_antisymm_iff] using
    (inv_bounds hf hw (left_mem_Icc.mpr zero_le_one) hp).symm

theorem inv_anti (hb : b ∈ Icc (0:ℝ) 1) :
    StrictAntiOn (inverse f w b) (Ioi (0:ℝ)) := by
  intro p hp q hq h
  obtain ⟨ha,he⟩ := solve hf hw hb hp
  obtain ⟨hb',he'⟩ := solve hf hw hb hq
  exact ((mean_anti hf hw hb.1).lt_iff_gt ha hb').mp (he.trans_lt (h.trans_eq he'.symm))

theorem velocity_anti (hx : x ∈ openLevels) :
    StrictAntiOn (velocity f w x) (Ioi (0:ℝ)) :=
  fun _ hp _ hq he => div_lt_div_of_pos_right (inv_anti hf hw (B_mem hx) hp hq he) (B_pos hx)

theorem velocity_pos (hx : x ∈ openLevels) (hp : 0 < p) :
    0 < velocity f w x p := div_pos (solve hf hw (B_mem hx) hp).1 (B_pos hx)

theorem vel_bounds (hx : x ∈ openLevels) (hp : 0 < p) :
    1/(p*B x)-disp f sHigh ≤ velocity f w x p ∧ velocity f w x p ≤ 1/(p*B x) := by
  obtain ⟨hl,hr⟩ := inv_bounds hf hw (B_mem hx) hp
  have hv := div_le_div_of_nonneg_right hl (B_pos hx).le
  rw [sub_div,div_div,mul_div_cancel_left₀ _ (B_pos hx).ne'] at hv
  exact ⟨hv,by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hr (B_pos hx).le⟩

theorem press_pos (hx : x ∈ levels) : 0 < press f w x :=
  mul_pos width_pos (hf.mean_pos hw hx)

theorem recover_low (hx : x ∈ levels) : velocity f w x (press f w x) = low f x := by
  have hb := B_pos (levels_open hx)
  have hv : 0 < B x * low f x := mul_pos hb (div_pos (hf.vel_pos low_band hx) width_pos)
  have he : mean f w (B x) (B x * low f x) = press f w x := by
    unfold mean avg total press Shape.mean
    rw [← mul_div_assoc,← integral_const_mul]
    refine congrArg (· / f.travel w) (setIntegral_congr_fun measurableSet_Icc fun s _ => ?_)
    unfold recip low Shape.vel Shape.P disp
    rw [show B x * ((f.u x + f.r sLow)/width) + B x * ((f.r s-f.r sLow)/width) =
      B x * (f.u x + f.r s)/width by ring,div_div_eq_mul_div]
    ring
  rw [velocity,← he,recover hf hw (B_mem (levels_open hx)) hv,mul_div_cancel_left₀ _ hb.ne']

end TrialFlow

end PeriodicFronts
