module
public import Solutions.EndSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted square with zero limits at both ends of the exterior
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

def weighted (f : Shape) (w : ℝ → ℝ) (p x : ℝ) := (1-x)*offset f w p x ^ 2

def flux (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  2 * offset f w p x * ((1-x)*slope f w p x) - offset f w p x ^ 2

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem weighted_deriv (hr : Regular f w) (hp : 0 < p) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (weighted f w p) (flux f w p x) x := by
  have hh := offset_deriv hf hw hr hp hx
  refine (((hasDerivAt_id' x).const_sub 1).fun_mul (hh.pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,flux]
  ring

theorem weighted_left (hp : 0 < p) :
    Tendsto (weighted f w p) (𝓝[>] f.z sLow) (𝓝 0) := by
  have hz := hf.level low_band
  have hc : ContinuousOn (weighted f w p) levels :=
    (continuousOn_const.sub continuousOn_id).mul ((offset_cont hf hw hp).pow 2)
  have h := (hc _ hz).tendsto.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT hz.2) (fun _ hx => ⟨hz.1.trans hx.1.le,hx.2⟩)))
  simpa only [weighted,offset,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] using h

theorem weighted_right (hp : 0 < p) :
    Tendsto (weighted f w p) (𝓝[<] 1) (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => (1-x) * p^2) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (1-x)*p^2) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa only [sub_self,zero_mul] using
      ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  rw [Real.norm_eq_abs,weighted,abs_mul,abs_pow,abs_of_pos (sub_pos.mpr hx.2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (offset_le hf hw hp hx) 2) (sub_nonneg.mpr hx.2.le)

end EndGap

end PeriodicFronts
