module
public import Solutions.AmbientFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Gaussian composition laws

We check the convolution constants by completing the square with the given
viscosity. The identity for the differentiated kernel uses the odd moment
of the centered Gaussian.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε a b : ℝ}

theorem convL_shift (k u : L1) (z : ℝ) :
    convL (shiftLp k z) u = shiftLp (convL k u) z := by
  apply Lp.ext
  have he := (convL_ae k u).comp_tendsto
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.tendsto_ae
  refine (convL_version (shiftLp_ae k z) (EventuallyEq.refl _ _)).trans ?_
  refine EventuallyEq.trans ?_ ((shiftLp_ae _ _).trans he).symm
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, sweep, sub_right_comm x z]

theorem convL_assoc (k l u : L1) :
    convL (convL k l) u = convL k (convL l u) := by
  have he : ∀ v : L1, smear k v = convL k v :=
    fun v => smear_eq_convL (EventuallyEq.refl _ _) v
  have hi := smear_int (by simp) (l1_integrable k) l
  rw [← he l, ← he (convL l u), convL_comm _ u, ← convMap_apply, smear,
    ← (convMap u).integral_comp_comm hi, smear]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_smul, convMap_apply, convL_comm u, convL_shift]

theorem heat_split (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    kernel ε a (x-y) * kernel ε b y =
      kernel ε (a+b) x * kernel ε (a*b/(a+b)) (y-b*x/(a+b)) := by
  have hn : √(4*π*ε*a) * √(4*π*ε*b) =
      √(4*π*ε*(a+b)) * √(4*π*ε*(a*b/(a+b))) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -((x-y)^2)/(4*ε*a) + -(y^2)/(4*ε*b) =
      -(x^2)/(4*ε*(a+b)) + -((y-b*x/(a+b))^2)/(4*ε*(a*b/(a+b))) := by
    field_simp
    ring
  simp only [kernel, div_mul_div_comm, ← exp_add, he, hn]

theorem heat_sweep_heat (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    sweep (kernel ε a) (kernel ε b) = kernel ε (a+b) := by
  funext x
  simp only [sweep, heat_split hε ha hb, integral_const_mul, integral_sub_right_eq_self,
    heat_mass hε (by positivity : 0 < a*b/(a+b)), mul_one]

theorem heat_sweep_heatX (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    sweep (kernel ε a) (kernelX ε b) = kernelX ε (a+b) := by
  funext x
  let v := a*b/(a+b)
  have hv : 0 < v := by unfold v; positivity
  let m := b*x/(a+b)
  have h : ∀ y, kernel ε a (x-y) * kernelX ε b y =
      kernelX ε (a+b) x * kernel ε v (y-m) +
      (v/b * kernel ε (a+b) x) * kernelX ε v (y-m) := by
    intro y
    rw [kernelX, mul_left_comm, heat_split hε ha hb, kernelX, kernelX]
    change -(y/(2*ε*b)) * (kernel ε (a+b) x * kernel ε v (y-m)) = _
    unfold m
    field_simp
    ring
  have h₁ : Integrable (fun y => kernel ε v (y-m)) :=
    (measurePreserving_sub_right volume m).integrable_comp_of_integrable (heat_int hε hv)
  have h₂ : Integrable (fun y => kernelX ε v (y-m)) :=
    (measurePreserving_sub_right volume m).integrable_comp_of_integrable (heatX_int hε hv)
  simp only [sweep, h]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub_right_eq_self, integral_sub_right_eq_self,
    heat_mass hε hv, heatX_mass hε hv, mul_zero, add_zero, mul_one]

theorem heatL_add (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    convL (heatL ε a) (heatL ε b) = heatL ε (a+b) := by
  apply Lp.ext
  refine (convL_version (heatL_ae hε ha) (heatL_ae hε hb)).trans ?_
  rw [heat_sweep_heat hε ha hb]
  exact (heatL_ae hε (add_pos ha hb)).symm

theorem heatXL_add (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    convL (heatL ε a) (heatXL ε b) = heatXL ε (a+b) := by
  apply Lp.ext
  refine (convL_version (heatL_ae hε ha) (heatXL_ae hε hb)).trans ?_
  rw [heat_sweep_heatX hε ha hb]
  exact (heatXL_ae hε (add_pos ha hb)).symm

theorem heatForcing_add (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (q : Ambient) :
    convL (heatL ε a) (heatForcing ε b q) = heatForcing ε (a+b) q := by
  rw [heatForcing, convL_add, ← convL_assoc, ← convL_assoc,
    heatXL_add hε ha hb, heatL_add hε ha hb, heatForcing]

end PeriodicFronts
