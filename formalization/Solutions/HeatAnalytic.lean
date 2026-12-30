module
public import Solutions.GaussianSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time analyticity of the two physical kernels as L¹ classes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

namespace GaussianFamily
variable {ε t : ℝ}

def bare (ε t : ℝ) := vector (fun _ => 1) (1/(4*ε*t))
def first (ε t : ℝ) := vector (fun x => x) (1/(4*ε*t))

theorem bare_int (ht : 0 < t) : Integrable (weight (fun _ => 1) t) := by
  unfold weight
  simpa using integrable_exp_neg_mul_sq ht

theorem first_int (ht : 0 < t) : Integrable (weight (fun x => x) t) :=
  integrable_mul_exp_neg_mul_sq ht

theorem exponent_analytic (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (fun r : ℝ => 1/(4*ε*r)) t := by
  have h : AnalyticAt ℝ (fun r : ℝ => 4*ε*r) t := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.div h (by dsimp; positivity)

theorem bare_analytic (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (bare ε) t :=
  (analytic continuous_const (fun _ hb => bare_int hb)
    (by positivity : 0 < 1/(4*ε*t))).comp_of_eq (exponent_analytic hε ht) rfl

theorem first_analytic (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (first ε) t :=
  (analytic continuous_id' (fun _ hb => first_int hb)
    (by positivity : 0 < 1/(4*ε*t))).comp_of_eq (exponent_analytic hε ht) rfl

theorem total (hε : 0 < ε) (ht : 0 < t) :
    partialMass univ (bare ε t) = √(4*π*ε*t) := by
  unfold bare
  rw [partialMass_apply,setIntegral_univ,integral_congr_ae
    (vector_ae (bare_int (by positivity : 0 < 1/(4*ε*t))))]
  unfold weight
  simp only [one_mul]
  rw [integral_gaussian, show π / (1/(4*ε*t)) = 4*π*ε*t by rw [div_div_eq_mul_div]; ring]

theorem prefactor (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (fun r => (partialMass univ (bare ε r))⁻¹) t := by
  have hm : AnalyticAt ℝ (fun r => partialMass univ (bare ε r)) t :=
    ((partialMass univ).analyticAt _).comp (bare_analytic hε ht)
  exact hm.inv (by dsimp; rw [total hε ht]; positivity)

end GaussianFamily

open GaussianFamily
variable {ε t : ℝ}

theorem heatL_analytic (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (heatL ε) t := by
  refine ((prefactor hε ht).smul (bare_analytic hε ht)).congr ?_
  filter_upwards [eventually_gt_nhds ht] with r hr
  change (partialMass univ (bare ε r))⁻¹ • bare ε r = heatL ε r
  rw [total hε hr]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (√(4*π*ε*r))⁻¹ (bare ε r),
    vector_ae (bare_int (by positivity : 0 < 1/(4*ε*r))),heatL_ae hε hr] with x hx hx' hx''
  rw [hx,Pi.smul_apply,smul_eq_mul,hx'',bare,hx',weight,kernel,
    show -(1/(4*ε*r))*x^2 = -(x^2)/(4*ε*r) by ring]
  ring

theorem heatXL_analytic (hε : 0 < ε) (ht : 0 < t) :
    AnalyticAt ℝ (heatXL ε) t := by
  have hd : AnalyticAt ℝ (fun r : ℝ => 2*ε*r) t := analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℝ (fun r => -(2*ε*r)⁻¹ * (partialMass univ (bare ε r))⁻¹) t :=
    (hd.inv (by dsimp; positivity)).neg.mul (prefactor hε ht)
  refine (hc.smul (first_analytic hε ht)).congr ?_
  filter_upwards [eventually_gt_nhds ht] with r hr
  change (-(2*ε*r)⁻¹ * (partialMass univ (bare ε r))⁻¹) • first ε r = heatXL ε r
  rw [total hε hr]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (-(2*ε*r)⁻¹ * (√(4*π*ε*r))⁻¹) (first ε r),
    vector_ae (first_int (by positivity : 0 < 1/(4*ε*r))),heatXL_ae hε hr] with x hx hx' hx''
  rw [hx,Pi.smul_apply,smul_eq_mul,hx'',first,hx',weight,kernelX,kernel,
    show -(1/(4*ε*r))*x^2 = -(x^2)/(4*ε*r) by ring]
  ring

end FieldCone
end PeriodicFronts
