module
public import Solutions.EndPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A Hardy estimate measured by exterior dissipation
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem flux_cont (hp : 0 < p) :
    ContinuousOn (flux f w p) (Ico (f.z sLow) 1) := by
  have ho := (offset_cont hf hw hp).mono (fun _ hx => outer_mem hf hx)
  exact ((continuousOn_const.mul ho).mul ((continuousOn_const.sub continuousOn_id).mul
    (slope_cont hf hw hn hr hp))).sub (ho.pow 2)

theorem flux_int (hp : 0 < p) :
    IntegrableOn (flux f w p) (Ico (f.z sLow) 1) := by
  obtain ⟨C,hc,he⟩ := hr.grad_bound hn hf
  refine bounded_int (C := 2*p*C+p^2) (flux_cont hn hf hw hr hp) (fun x hx => ?_)
  have hv := offset_le hf hw hp (outer_mem hf hx)
  have hh := (mul_le_mul_of_nonneg_left (slope_le hf hw hp (outer_mem hf hx))
    (sub_nonneg.mpr hx.2.le)).trans (he x hx)
  rw [flux]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos two_pos,abs_of_pos (sub_pos.mpr hx.2)]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hv two_pos.le) hh
      (mul_nonneg (sub_nonneg.mpr hx.2.le) (abs_nonneg _)) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hv 2)

theorem flux_zero (hp : 0 < p) :
    (∫ x in Ico (f.z sLow) 1, flux f w p x) = 0 := by
  have hz := hf.level low_band
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.2
    (fun _ hx => weighted_deriv hf hw hr hp ⟨hz.1.trans_lt hx.1,hx.2⟩)
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.2.le).mpr
      (flux_int hn hf hw hr hp)) (weighted_left hf hw hp) (weighted_right hf hw hp)
  rw [intervalIntegral.integral_of_le hz.2.le,← integral_Ico_eq_integral_Ioc,sub_self] at he
  exact he

theorem hardy (hg : gap d ≤ 1/2) (hp : 0 < p) (hs : 1-f.z sLow ≤ 4*p*gap d) :
    (∫ x in Ico (f.z sLow) 1, offset f w p x^2) ≤
      320*p*gap d * (TrialFlow.trial d f w).No^2 := by
  have hi := (outside_int hn hf hw hr).const_mul (320*p*gap d)
  have hj := offset_sq_int hf hw hp
  have hk := (flux_int hn hf hw hr hp).const_mul 2
  have he := setIntegral_mono_on (hj.add hk) hi measurableSet_Ico (fun x hx => by
    simp only [Pi.add_apply,flux]
    linarith only [slope_bound hf hw hn hg hp hs hx,
      sq_nonneg (offset f w p x - 2*((1-x)*slope f w p x))])
  simp only [Pi.add_apply] at he
  rwa [integral_add hj hk,integral_const_mul,integral_const_mul,flux_zero hn hf hw hr hp,
    mul_zero,add_zero,← outside_square hn hf hw] at he

end EndGap

end PeriodicFronts
