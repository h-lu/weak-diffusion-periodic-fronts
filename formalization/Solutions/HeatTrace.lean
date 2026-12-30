module
public import Solutions.Uniqueness
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat action at time zero

Translation continuity is used on the whole line for L¹, with the same
argument available in L². No uniform continuity of the data is required.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology ENNReal
set_option autoImplicit false

abbrev SpaceLp (p : ℝ≥0∞) := Lp ℝ p (volume : Measure ℝ)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε t : ℝ}

def shiftLp (u : SpaceLp p) (z : ℝ) : SpaceLp p :=
  Lp.compMeasurePreserving (fun x => x-z) (measurePreserving_sub_right volume z) u

omit [Fact (1 ≤ p)] in
theorem shiftLp_ae (u : SpaceLp p) (z : ℝ) :
    (shiftLp u z : ℝ → ℝ) =ᵐ[volume] fun x => u (x-z) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume z)

omit [Fact (1 ≤ p)] in
@[simp] theorem shiftLp_norm (u : SpaceLp p) (z : ℝ) : ‖shiftLp u z‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_sub_right volume z)

omit [Fact (1 ≤ p)] in
@[simp] theorem shiftLp_zero (u : SpaceLp p) : shiftLp u 0 = u := by
  apply Lp.ext
  simpa using shiftLp_ae u 0

theorem continuous_shiftLp (hp : p ≠ ∞) (u : SpaceLp p) : Continuous (shiftLp u) := by
  let g : ℝ → C(ℝ, ℝ) := fun z => ⟨fun x => x-z, by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_snd.sub continuous_fst
  exact (continuous_const (y := u)).compMeasurePreservingLp hg
    (fun z => measurePreserving_sub_right volume z) hp

def smear (k : ℝ → ℝ) (u : SpaceLp p) : SpaceLp p :=
  ∫ z, k z • shiftLp u z

theorem smear_int (hp : p ≠ ∞) {k : ℝ → ℝ} (hk : Integrable k) (u : SpaceLp p) :
    Integrable (fun z => k z • shiftLp u z) :=
  hk.smul_bdd ‖u‖ (continuous_shiftLp hp u).aestronglyMeasurable
    (Eventually.of_forall fun z => (shiftLp_norm u z).le)

theorem smear_eq_convL {k : ℝ → ℝ} {K : L1} (hk : (K : ℝ → ℝ) =ᵐ[volume] k) (u : L1) :
    smear k u = convL K u := by
  have hi := (l1_integrable K).congr hk
  have hv : AEStronglyMeasurable (Function.uncurry fun z x => u (x-z) * k z)
      (volume.prod volume) :=
    (sweep_product (l1_integrable u) hi).swap.aestronglyMeasurable
  have hs := l1_integral_versions (smear_int (by simp) hi u) hv (by
    refine Eventually.of_forall fun z => ?_
    filter_upwards [Lp.coeFn_smul (k z) (shiftLp u z), shiftLp_ae u z] with x hx hy
    simp only [hx, Pi.smul_apply, smul_eq_mul, hy, mul_comm])
  apply Lp.ext
  refine hs.2.trans ?_
  have he := convL_version hk (EventuallyEq.refl _ (u : ℝ → ℝ))
  rw [sweep_comm] at he
  exact he.symm

theorem heat_rescale (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    √t * kernel ε t (√t * z) = kernel ε 1 z := by
  simp only [kernel, mul_pow, sq_sqrt ht.le, mul_one,
    show -(t*z^2)/(4*ε*t) = -(z^2)/(4*ε) by field_simp]
  rw [sqrt_mul (by positivity : 0 ≤ 4*π*ε)]
  field_simp

def heatAction (ε t : ℝ) (u : SpaceLp p) : SpaceLp p :=
  ∫ z, kernel ε 1 z • shiftLp u (√t * z)

@[simp] theorem heatAction_zero (hε : 0 < ε) (u : SpaceLp p) : heatAction ε 0 u = u := by
  simp only [heatAction, sqrt_zero, zero_mul, shiftLp_zero, integral_smul_const,
    heat_mass hε (by norm_num : (0 : ℝ) < 1), one_smul]

theorem heatAction_smear (hε : 0 < ε) (ht : 0 < t) (u : SpaceLp p) :
    heatAction ε t u = smear (kernel ε t) u := by
  have hs := sqrt_pos.mpr ht
  have he := Measure.integral_comp_mul_left (fun z => kernel ε t z • shiftLp u z) (√t)
  rw [abs_of_pos (inv_pos.mpr hs)] at he
  unfold heatAction smear
  simp only [← heat_rescale hε ht, mul_smul, integral_smul]
  rw [he, smul_inv_smul₀ hs.ne']

theorem heatAction_convL (hε : 0 < ε) (ht : 0 < t) (u : L1) :
    heatAction ε t u = convL (heatL ε t) u :=
  (heatAction_smear hε ht u).trans (smear_eq_convL (heatL_ae hε ht) u)

theorem heatAction_cont (hp : p ≠ ∞) (hε : 0 < ε) (u : SpaceLp p) :
    Continuous (fun t => heatAction ε t u) := by
  have h := continuous_shiftLp hp u
  refine continuous_iff_continuousAt.mpr ?_
  intro t
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t z => kernel ε 1 z • shiftLp u (√t*z))
    (f := fun z => kernel ε 1 z • shiftLp u (√t*z))
    (fun z => |kernel ε 1 z| * ‖u‖) ?_ ?_ ((heat_int hε one_pos).abs.mul_const _) ?_
  · exact Eventually.of_forall fun r => ((heat_cont ε 1).smul
      (h.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun z => by
      simp only [norm_smul, Real.norm_eq_abs, shiftLp_norm, le_refl]
  · exact Eventually.of_forall fun z => (continuous_const (y := kernel ε 1 z) |>.smul
      (h.comp (Real.continuous_sqrt.mul (continuous_const (y := z))))).tendsto t

theorem freeL_eq (hε : 0 < ε) (ht : 0 ≤ t) (q : Ambient) :
    freeL ε t q = heatAction ε t (q.fst - refExcess) := by
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht, heatAction_zero hε, freeL, ite_eq_left rfl]
  rw [heatAction_convL hε ht, freeL, ite_eq_right ht.ne', initialL]

end PeriodicFronts
