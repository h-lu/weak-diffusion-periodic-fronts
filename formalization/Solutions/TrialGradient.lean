module
public import Solutions.TrialStretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The scaled pressure gradient on the whole level interval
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

theorem press_smooth (hf : f.Valid d) (hr : RegularSlope f.u) (hw : Speed w) :
    ContDiffOn ℝ ∞ (press f w) openLevels :=
  contDiffOn_const.mul (mean_smooth hw hf hr)

theorem press_deriv (hf : f.Valid d) (hr : RegularSlope f.u) (hw : Speed w)
    (hx : x ∈ levels) :
    HasDerivAt (press f w) (deriv (press f w) x) x :=
  ((press_smooth hf hr hw).contDiffAt (isOpen_Ioo.mem_nhds (levels_open hx))
    |>.differentiableAt (by simp)).hasDerivAt

theorem press_identity (hf : f.Valid d) (hr : RegularSlope f.u) (hw : Speed w)
    (hx : x ∈ levels) :
    B x * deriv (press f w) x =
      width * (2*x*f.mean w x - f.second w x * (B x^2 * deriv f.u x)) := by
  have hd : HasDerivAt (press f w) (width * deriv (f.mean w) x) x :=
    (pressure_diff hw hf hr (levels_open hx)).const_mul width
  rw [hd.deriv,mul_left_comm,pressure_id hw hf hr (levels_open hx),second hw hf hx,meanSq]
  ring

theorem pressure_moments (hf : f.Valid d) (hr : Readout d k M f) (hw : Speed w)
    (hx : x ∈ levels) :
    f.mean w x ≤ 1/k ∧ f.second w x ≤ (1/k)^2 := by
  have he (s : ℝ) (hs : s ∈ band) : f.P s x ≤ 1/k :=
    one_div_le_one_div_of_le (hr.read _ hs).pos ((hr.read _ hs).slope x hx).1
  have h₁ := avg_le hf hw (hf.P_cont hx) continuousOn_const he
  have h₂ := avg_le hf hw ((hf.P_cont hx).pow 2) continuousOn_const
    (fun s hs => pow_le_pow_left₀ (one_div_pos.mpr ((hf.frozen_at hs).1 x hx)).le (he s hs) 2)
  rw [avg_const hf hw] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem scaled_grad (hf : f.Valid d) (hr : Readout d k M f) (hw : Speed w)
    (hx : x ∈ levels) (hu : |B x^2 * deriv f.u x| ≤ C) :
    |B x * deriv (press f w) x| ≤ width * (2*(1/k)+(1/k)^2*C) := by
  have hm := pressure_moments hf hr hw hx
  have hk := (hr.read _ low_band).pos
  rw [press_identity hf hr.regular hw hx,abs_mul,abs_of_pos width_pos]
  apply mul_le_mul_of_nonneg_left _ width_pos.le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le hx.1) (hf.mean_pos hw hx).le),
    abs_mul,abs_of_pos (Reset.second_pos hf hw hx)]
  exact add_le_add (mul_le_mul (mul_le_of_le_one_right two_pos.le hx.2.le)
    hm.1 (hf.mean_pos hw hx).le two_pos.le)
    (mul_le_mul hm.2 hu (abs_nonneg _) (sq_nonneg _))

def mirrorPress (f : Shape) (w : ℝ → ℝ) (x : ℝ) := width * mirror f w x

theorem mirror_eqOn (f : Shape) (w : ℝ → ℝ) : EqOn (mirrorPress f w) (press f w) levels :=
  fun _ hx => congrArg (width * ·) (mirror_eq f w hx)

theorem mirror_same_press (he : SameShape f g) (hr : RegularSlope f.u) (w : ℝ → ℝ) :
    EqOn (press f w) (mirrorPress g w) openLevels :=
  fun _ hx => congrArg (width * ·) (mirror_same he w hr hx)

theorem gradient_uniform (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w) :
    ∃ C, 0 < C ∧ ∀ t, ∀ x ∈ levels, |B x * deriv (mirrorPress (G t) w) x| ≤ C := by
  obtain ⟨_,_,k,_,H,h,he⟩ := ho.extract hl
  obtain ⟨C,hc,hu⟩ := slope_uniform h hl
  have hk := ((h.readout 0).read _ low_band).pos
  have hW := width_pos
  refine ⟨width * (2*(1/k)+(1/k)^2*C),by positivity,fun t x hx => ?_⟩
  rw [← (mirror_same_press (he t) (h.readout t).regular w).deriv isOpen_Ioo (levels_open hx)]
  exact scaled_grad (h.valid t) (h.readout t) hw hx (hu _ _ hx)

end TrialFlow

end PeriodicFronts
