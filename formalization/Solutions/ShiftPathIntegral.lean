module
public import Solutions.ShiftCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating to the open endpoint without a limiting pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem path_left :
    Tendsto (pathValue d f w) (𝓝[>] (f.z sLow)) (𝓝 (pathValue d f w (f.z sLow))) := by
  have hz := hf.level low_band
  exact ((path_cont hn hf hw) _ hz).tendsto.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT hz.2) (fun _ hx => ⟨hz.1.trans hx.1.le,hx.2⟩)))

theorem path_right : Tendsto (pathValue d f w) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  have he : Tendsto (fun x : ℝ => b*(bound d a*(1-x))) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => b*(bound d a*(1-x))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id'))
    simpa only [sub_self,mul_zero] using
      ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  rw [Real.norm_eq_abs,pathValue,gapValue,← mul_sub,abs_mul,abs_of_pos (press_pos hf hw hx)]
  have hi := opt_incr_bound hn hf hw ha (fun _ hy => (h _ hy).1) (h _ hx).1
    (level_interval hx) (right_mem_Icc.mpr zero_le_one)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2.le)] at hi
  exact mul_le_mul (h _ hx).2 hi (abs_nonneg _) hb.le

theorem path_integral (hr : Regular f w) :
    (∫ y in Ico (f.z sLow) 1, termDiff d f w y * deriv (press f w) y) +
      (∫ y in Ico (f.z sLow) 1, corrDiff d f w y * deriv (press f w) y) =
      pathValue d f w (f.z sLow) := by
  have hu := term_int hn hf hw hr
  have hv := corr_int hn hf hw hr
  have hz := (hf.level low_band).2
  have hd (y : ℝ) (hy : y ∈ Ioo (f.z sLow) 1) :
      HasDerivAt (pathValue d f w) (-(termDiff d f w y * deriv (press f w) y +
        corrDiff d f w y * deriv (press f w) y)) y := by
    rw [← add_mul]
    exact path_deriv hn hf hw hr (Ioo_subset_Ico_self hy)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz hd
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.le).mpr (hu.add hv).neg)
    (path_left hn hf hw) (path_right hn hf hw)
  rw [intervalIntegral.integral_of_le hz.le,← integral_Ico_eq_integral_Ioc,integral_neg,
    integral_add hu hv,zero_sub,neg_inj] at he
  exact he

end ShiftMode

end PeriodicFronts
