module
public import Solutions.MovingNumerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed averaging generator for a general moving shape
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem form_center (hx : x ∈ levels) (F : ℝ → ℝ) :
    form w (fun s => (f.P s x - f.mean w x) * F s) =
      Reset.act f w x (fun t => F (Cubic.level t)) * Reset.normal f w x :=
  ((eq_div_iff (Reset.normal_pos hf hw hx).ne').mp (Reset.act_band hw f x F)).symm

theorem form_pressure (hx : x ∈ levels) :
    form w (fun s => f.P s x) = Reset.normal f w x := by
  have he := form_center hf hw hx (fun _ => 1)
  simp only [mul_one,Reset.act_one hf hw hx,one_mul] at he
  rwa [form_sub hw (hf.P_cont hx) continuousOn_const,form_const hw,sub_zero] at he

theorem form_covariance (hx : x ∈ levels) {F : ℝ → ℝ} (hc : ContinuousOn F band) :
    form w (fun s => f.P s x * F s) - f.mean w x * form w F =
      Reset.act f w x (fun t => F (Cubic.level t)) * Reset.normal f w x := by
  rw [← form_center hf hw hx,← form_scale,
    ← form_sub (F := fun s => f.P s x * F s) (H := fun s => f.mean w x * F s)
      hw ((hf.P_cont hx).mul hc) (continuousOn_const.mul hc)]
  simp only [sub_mul]

/-- The formula for linear does not require a stationary law. -/
theorem generator {H : ℝ → ℝ} (hu : Green.Smooth H) (hx : x ∈ levels) :
    linear f w H x = Reset.factor f w x * (Reset.sample f w H x - Green.dual H x) := by
  let F := fun s => H (f.z s) - H x
  have ha : Reset.act f w x (fun t => F (Cubic.level t)) =
      Reset.sample f w H x - H x := by
    change Reset.act f w x (fun t => H (Reset.Z f t)-H x) = _
    rw [Reset.act_sub hf hw hx (Reset.observed hf hu) continuousOn_const,
      Reset.act_const hf hw hx]
    rfl
  change f.second w x * L₀ H x +
      2 / f.travel w * form w (fun s => (f.P s x - f.mean w x) * F s) = _
  have ht := hf.travel_pos hw
  have hd : L₀ H x = 2*(B x*H x - B x*Green.dual H x) := by
    linarith only [Green.dual_identity H x]
  rw [form_center hf hw hx F,ha,hd,Reset.factor,Reset.normal]
  field_simp
  ring

theorem quotient (hr : RegularSlope f.u) (hx : x ∈ levels) (hc : ContinuousOn (observed f w) band) :
    (-form w (logRate f w x) - f.mean w x * (2*form w (observed f w))) / f.travel w =
      linear f w (f.mean w) x := by
  have hp := hf.P_cont hx
  have h₁ : ContinuousOn (fun s => diffusion f w x * f.P s x) band :=
    continuousOn_const.mul hp
  have h₂ : ContinuousOn (fun s => 2*(f.P s x * observed f w s)) band :=
    continuousOn_const.mul (hp.mul hc)
  have ha : form w (fun s => f.P s x * observed f w s) =
      Reset.sample f w (f.mean w) x * Reset.normal f w x + f.mean w x * form w (observed f w) :=
    sub_eq_iff_eq_add.mp (form_covariance hf hw hx hc)
  unfold logRate
  rw [form_sub hw h₁ h₂,form_scale,form_scale,form_pressure hf hw hx,ha,
    generator hf hw (regular hw hf hr) hx,dual_id hw hf hr (levels_open hx),
    Reset.normal,Reset.factor]
  have ht := hf.travel_pos hw
  field_simp
  ring

end Moving

end PeriodicFronts
