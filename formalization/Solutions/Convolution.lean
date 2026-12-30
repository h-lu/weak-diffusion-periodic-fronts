module
public import Solutions.PhysicalFlux
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convolution and parameter integration on real L¹

The operations on classes are related to explicit versions by a.e. equalities.
Only the integrated versions used in Fubini need joint measurability.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

/-- Time integration of L¹ classes with a jointly measurable choice of versions.
No joint measurability of Lean's representatives is used. -/
theorem l1_integral_versions {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {v : α → L1} {V : α → ℝ → ℝ} (hv : Integrable v μ)
    (hV : AEStronglyMeasurable (Function.uncurry V) (μ.prod volume))
    (h : ∀ᵐ r ∂μ, (v r : ℝ → ℝ) =ᵐ[volume] V r) :
    Integrable (Function.uncurry V) (μ.prod volume) ∧
    (((∫ r, v r ∂μ) : L1) : ℝ → ℝ) =ᵐ[volume] (fun x => ∫ r, V r x ∂μ) := by
  have hi : Integrable (Function.uncurry V) (μ.prod volume) := by
    refine (integrable_prod_iff hV).mpr ⟨h.mono (fun r hr => (l1_integrable _).congr hr), ?_⟩
    refine hv.norm.congr (h.mono fun r hr => ?_)
    dsimp only [Function.uncurry]
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact integral_congr_ae (hr.fun_comp (fun x : ℝ => ‖x‖))
  refine ⟨hi, Integrable.ae_eq_of_forall_setIntegral_eq _ _ (l1_integrable _)
    hi.integral_prod_right ?_⟩
  intro s _ _
  change partialMass s (∫ r, v r ∂μ) = _
  rw [← (partialMass s).integral_comp_comm hv,
    ← integral_integral_swap (f := V) (hi.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))]
  exact integral_congr_ae (h.mono fun r hr =>
    integral_congr_ae (ae_restrict_of_ae hr))

/-- Convolution in input coordinates. -/
def sweep (k u : ℝ → ℝ) (x : ℝ) := ∫ y, k (x-y) * u y

theorem sweep_product {k u : ℝ → ℝ} (hk : Integrable k) (hu : Integrable u) :
    Integrable (Function.uncurry fun x y => k (x-y) * u y) (volume.prod volume) := by
  have hi := hu.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk
  simp only [ContinuousLinearMap.mul_apply'] at hi
  simpa only [Function.uncurry, mul_comm] using! hi

theorem sweep_int {k u : ℝ → ℝ} (hk : Integrable k) (hu : Integrable u) :
    Integrable (sweep k u) := (sweep_product hk hu).integral_prod_left

theorem sweep_mass {k u : ℝ → ℝ} (hk : Integrable k) (hu : Integrable u) :
    (∫ x, sweep k u x) = (∫ z, k z) * ∫ y, u y := by
  unfold sweep
  rw [integral_integral_swap (sweep_product hk hu)]
  simp_rw [integral_mul_const, integral_sub_right_eq_self, integral_const_mul]

theorem sweep_estimate {k u : ℝ → ℝ} (hk : Integrable k) (hu : Integrable u) :
    (∫ x, |sweep k u x|) ≤ (∫ z, |k z|) * ∫ y, |u y| := by
  rw [← sweep_mass hk.abs hu.abs]
  refine integral_mono (sweep_int hk hu).abs (sweep_int hk.abs hu.abs) ?_
  intro x
  simp only [sweep, ← abs_mul]
  exact abs_integral_le_integral_abs

theorem ae_translate {f g : ℝ → ℝ} (he : f =ᵐ[volume] g) (x : ℝ) :
    (fun y => f (x-y)) =ᵐ[volume] fun y => g (x-y) :=
  he.comp_tendsto (quasiMeasurePreserving_sub_left_of_right_invariant volume x).tendsto_ae

theorem sweep_congr {k k' u u' : ℝ → ℝ} (hk : k =ᵐ[volume] k') (hu : u =ᵐ[volume] u') :
    sweep k u = sweep k' u' := by
  funext x
  exact integral_congr_ae ((ae_translate hk x).mul hu)

theorem sweep_comm (k u : ℝ → ℝ) : sweep k u = sweep u k := by
  funext x
  unfold sweep
  rw [← integral_sub_left_eq_self (fun y => k (x-y)*u y) volume x]
  simp only [sub_sub_cancel, mul_comm]

theorem sweep_integrand {k u : ℝ → ℝ} {C : ℝ} (hm : AEStronglyMeasurable k volume)
    (hb : ∀ z, |k z| ≤ C) (hu : Integrable u) (x : ℝ) :
    Integrable (fun y => k (x-y) * u y) := by
  exact hu.bdd_mul (c := C)
    (hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume x))
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)

theorem sweep_pointwise {k u : ℝ → ℝ} {C : ℝ} (hk : Integrable k)
    (hm : AEStronglyMeasurable u volume) (hb : ∀ᵐ z, |u z| ≤ C) (x : ℝ) :
    |sweep k u x| ≤ (∫ z, |k z|) * C := by
  have hi := (hk.comp_sub_left x).abs.mul_const C
  conv_rhs => rw [← integral_sub_left_eq_self (fun z => |k z|) volume x, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((hk.comp_sub_left x).mul_bdd hm (c := C) (by simpa only [Real.norm_eq_abs] using hb)).abs hi ?_)
  filter_upwards [hb] with y hy
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- Young's inequality and a continuous bilinear map, on L¹ equivalence classes. -/
def convL (k u : L1) : L1 :=
  (sweep_int (l1_integrable k) (l1_integrable u)).toL1 _

theorem convL_ae (k u : L1) :
    (convL k u : ℝ → ℝ) =ᵐ[volume] sweep k u :=
  (sweep_int (l1_integrable k) (l1_integrable u)).coeFn_toL1

theorem convL_version {k u : L1} {g v : ℝ → ℝ}
    (hk : (k : ℝ → ℝ) =ᵐ[volume] g) (hu : (u : ℝ → ℝ) =ᵐ[volume] v) :
    (convL k u : ℝ → ℝ) =ᵐ[volume] sweep g v := by
  rw [← sweep_congr hk hu]
  exact convL_ae k u

theorem convL_norm (k u : L1) : ‖convL k u‖ ≤ ‖k‖ * ‖u‖ := by
  have he : (fun x => |convL k u x|) =ᵐ[volume] (fun x => |sweep k u x|) :=
    (convL_ae k u).fun_comp abs
  rw [l1_norm, l1_norm, l1_norm, integral_congr_ae he]
  exact sweep_estimate (l1_integrable _) (l1_integrable _)

theorem convL_mass (k u : L1) : (∫ x, convL k u x) = (∫ z, k z) * ∫ y, u y := by
  rw [integral_congr_ae (convL_ae k u)]
  exact sweep_mass (l1_integrable _) (l1_integrable _)

theorem convL_comm (k u : L1) : convL k u = convL u k := by
  apply Lp.ext
  refine (convL_ae k u).trans ?_
  rw [sweep_comm]
  exact (convL_ae u k).symm

theorem convL_add (k u v : L1) : convL k (u+v) = convL k u + convL k v := by
  apply Lp.ext
  refine (convL_version (EventuallyEq.refl _ _) (Lp.coeFn_add u v)).trans ?_
  filter_upwards [(sweep_product (l1_integrable k) (l1_integrable u)).prod_right_ae,
    (sweep_product (l1_integrable k) (l1_integrable v)).prod_right_ae, convL_ae k u,
    convL_ae k v, Lp.coeFn_add (convL k u) (convL k v)] with x hu hv eu ev e
  rw [e, Pi.add_apply, eu, ev]
  simp only [sweep, Pi.add_apply, mul_add]
  exact integral_add hu hv

theorem convL_smul (k u : L1) (c : ℝ) : convL k (c • u) = c • convL k u := by
  apply Lp.ext
  refine (convL_version (EventuallyEq.refl _ _) (Lp.coeFn_smul c u)).trans ?_
  filter_upwards [convL_ae k u, Lp.coeFn_smul c (convL k u)] with x eu e
  simp only [e, eu, Pi.smul_apply, smul_eq_mul, sweep, mul_left_comm _ c, integral_const_mul]

def convMap : L1 →L[ℝ] L1 →L[ℝ] L1 :=
  LinearMap.mkContinuous₂
    { toFun := fun k =>
        { toFun := convL k
          map_add' := convL_add k
          map_smul' := fun c u => convL_smul k u c }
      map_add' := by
        intro k l
        ext1 u
        change convL (k+l) u = convL k u + convL l u
        rw [convL_comm, convL_add, convL_comm u k, convL_comm u l]
      map_smul' := by
        intro c k
        ext1 u
        change convL (c • k) u = c • convL k u
        rw [convL_comm, convL_smul, convL_comm u k] }
    1 (fun k u => by rw [one_mul]; exact convL_norm k u)

theorem convMap_apply (k u : L1) : convMap k u = convL k u := rfl

theorem convL_sub (k u v : L1) : convL k (u-v) = convL k u - convL k v :=
  map_sub (convMap k) u v

theorem convL_dist (k u v : L1) : dist (convL k u) (convL k v) ≤ ‖k‖ * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← convL_sub]
  exact convL_norm _ _

theorem convL_tendsto {α : Type*} {l : Filter α} {K V : α → L1} {k v : L1}
    (hk : Tendsto K l (𝓝 k)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun x => convL (K x) (V x)) l (𝓝 (convL k v)) := by
  have hc : Continuous (fun p : L1 × L1 => convMap p.1 p.2) :=
    (convMap.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (k,v)).comp (hk.prodMk_nhds hv)

end PeriodicFronts
