module
public import Solutions.Convolution
public import Solutions.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of the two heat operators at positive lag

We use the equality of the limiting L¹ norms (Scheffé's argument) for
strong continuity of kernels. For point evaluations use a local supremum
bound on the kernel and continuity in L¹ of the input.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false

theorem l1_norm_congr {a : L1} {f : ℝ → ℝ} (h : (a : ℝ → ℝ) =ᵐ[volume] f) :
    ‖a‖ = ∫ z, |f z| := by
  rw [l1_norm]
  exact integral_congr_ae (h.fun_comp abs)

theorem l1_dist_congr {a b : L1} {f g : ℝ → ℝ} (ha : (a : ℝ → ℝ) =ᵐ[volume] f)
    (hb : (b : ℝ → ℝ) =ᵐ[volume] g) :
    dist a b = ∫ z, |f z - g z| := by
  rw [l1_dist]
  exact integral_congr_ae ((ha.sub hb).fun_comp abs)

/-- A signed version of Scheffé's lemma with separate versions at each index. -/
theorem l1_scheffe {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {v : α → L1} {u : L1} {V : α → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[volume] U)
    (hv : ∀ᶠ i in l, (v i : ℝ → ℝ) =ᵐ[volume] V i)
    (hp : ∀ᵐ z : ℝ, Tendsto (fun i => V i z) l (𝓝 (U z)))
    (hn : Tendsto (fun i => ‖v i‖) l (𝓝 ‖u‖)) : Tendsto v l (𝓝 u) := by
  let D := fun i z => |V i z| + |U z| - |V i z - U z|
  have hU := (l1_integrable u).congr hu
  have hV := hv.mono (fun i h => (l1_integrable (v i)).congr h)
  have hD : ∀ᶠ i in l, Integrable (D i) :=
    hV.mono fun i hi => (hi.abs.add hU.abs).sub (hi.sub hU).abs
  have hbound : ∀ i, ∀ᵐ z : ℝ, ‖D i z‖ ≤ 2*|U z| := by
    intro i
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold D
    have h : |V i z - U z| ≤ |V i z| + |U z| := by
      simpa using abs_sub_le (V i z) 0 (U z)
    constructor <;> linarith [abs_nonneg (U z), abs_sub_abs_le_abs_sub (V i z) (U z)]
  have ht : Tendsto (fun i => ∫ z, D i z) l (𝓝 (∫ z, 2*|U z|)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 2*|U z|)
      (hD.mono fun i hi => hi.aestronglyMeasurable) (Eventually.of_forall hbound)
      (hU.abs.const_mul 2) ?_
    filter_upwards [hp] with z hz
    simpa [D, two_mul] using
      ((hz.abs.add_const |U z|).sub (hz.sub_const (U z)).abs)
  rw [integral_const_mul, ← l1_norm_congr hu] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (hn.add_const ‖u‖).sub ht
  rw [show ‖u‖ + ‖u‖ - 2 * ‖u‖ = 0 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [hv,hV] with i h hi
  dsimp only [D]
  have hsub : Integrable (fun z => V i z - U z) := hi.sub hU
  rw [integral_sub (hi.abs.fun_add hU.abs) hsub.abs, integral_add hi.abs hU.abs,
      ← l1_norm_congr h, ← l1_norm_congr hu, ← l1_dist_congr h hu]
  ring

/-- L¹ class of the heat kernel for positive viscosity and lag. -/
def heatL (ε a : ℝ) : L1 :=
  if h : 0 < ε ∧ 0 < a then (heat_int h.1 h.2).toL1 _ else 0

/-- L¹ class of its spatial derivative at positive lag. -/
def heatXL (ε a : ℝ) : L1 :=
  if h : 0 < ε ∧ 0 < a then (heatX_int h.1 h.2).toL1 _ else 0

variable {ε a : ℝ}

theorem heatL_ae (hε : 0 < ε) (ha : 0 < a) :
    (heatL ε a : ℝ → ℝ) =ᵐ[volume] kernel ε a := by
  rw [heatL, dite_eq_left ⟨hε, ha⟩]
  exact (heat_int hε ha).coeFn_toL1

theorem heatXL_ae (hε : 0 < ε) (ha : 0 < a) :
    (heatXL ε a : ℝ → ℝ) =ᵐ[volume] kernelX ε a := by
  rw [heatXL, dite_eq_left ⟨hε, ha⟩]
  exact (heatX_int hε ha).coeFn_toL1

theorem heatL_norm (hε : 0 < ε) (ha : 0 < a) : ‖heatL ε a‖ = 1 :=
  (l1_norm_congr (heatL_ae hε ha)).trans (heat_norm hε ha)

theorem heatXL_norm (hε : 0 < ε) (ha : 0 < a) : ‖heatXL ε a‖ = heatCost ε / √a :=
  (l1_norm_congr (heatXL_ae hε ha)).trans (heatX_norm hε ha)

theorem heatL_cont (hε : 0 < ε) (ha : 0 < a) : ContinuousAt (heatL ε) a := by
  have he := eventually_gt_nhds ha
  refine l1_scheffe (heatL_ae hε ha) (V := kernel ε) (he.mono fun t ht => heatL_ae hε ht)
    (Eventually.of_forall fun z => heat_limit hε ha tendsto_id tendsto_const_nhds) ?_
  rw [heatL_norm hε ha]
  exact tendsto_const_nhds.congr' (he.mono fun t ht => (heatL_norm hε ht).symm)

theorem heatXL_cont (hε : 0 < ε) (ha : 0 < a) : ContinuousAt (heatXL ε) a := by
  have he := eventually_gt_nhds ha
  refine l1_scheffe (heatXL_ae hε ha) (V := kernelX ε) (he.mono fun t ht => heatXL_ae hε ht)
    (Eventually.of_forall fun z => heatX_limit hε ha tendsto_id tendsto_const_nhds) ?_
  rw [heatXL_norm hε ha]
  have hc : ContinuousAt (fun t => heatCost ε / √t) a := by fun_prop (disch := positivity)
  exact hc.tendsto.congr' (he.mono fun t ht => (heatXL_norm hε ht).symm)

theorem sweep_error {k : ℝ → ℝ} {C : ℝ} (hk : Continuous k) (hb : ∀ z, |k z| ≤ C)
    (u v : L1) (x : ℝ) :
    |sweep k u x - sweep k v x| ≤ C * dist u v := by
  rw [sweep, sweep, ← integral_sub
    (sweep_integrand hk.aestronglyMeasurable hb (l1_integrable u) x)
    (sweep_integrand hk.aestronglyMeasurable hb (l1_integrable v) x),
    l1_dist, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _)
    (((l1_integrable u).sub (l1_integrable v)).abs.const_mul C) ?_)
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem sweep_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {K : α → ℝ → ℝ} {k : ℝ → ℝ} {v : α → L1} {u : L1}
    {z : α → ℝ} {x C : ℝ} (hv : Tendsto v l (𝓝 u)) (_hz : Tendsto z l (𝓝 x))
    (hK : ∀ᶠ i in l, Continuous (K i) ∧ ∀ y, |K i y| ≤ C)
    (hk : ∀ y : ℝ, Tendsto (fun i => K i (z i-y)) l (𝓝 (k (x-y)))) :
    Tendsto (fun i => sweep (K i) (v i) (z i)) l (𝓝 (sweep k u x)) := by
  have h₀ : Tendsto (fun i => sweep (K i) u (z i)) l (𝓝 (sweep k u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C*|u y|) ?_ ?_
      ((l1_integrable u).abs.const_mul C)
      (Eventually.of_forall fun y => (hk y).mul_const (u y))
    · exact hK.mono fun i hi =>
        (sweep_integrand hi.1.aestronglyMeasurable hi.2 (l1_integrable u) _).aestronglyMeasurable
    · filter_upwards [hK] with i hi
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hi.2 _) (abs_nonneg _)
  have h₁ : Tendsto (fun i => sweep (K i) (v i) (z i) - sweep (K i) u (z i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
      (g := fun i => C * dist (v i) u) ?_ ?_
    · filter_upwards [hK] with i hi
      rw [Real.norm_eq_abs]
      exact sweep_error hi.1 hi.2 _ _ _
    · simpa using (tendsto_iff_dist_tendsto_zero.mp hv).const_mul C
  simpa only [sub_add_cancel, zero_add] using h₁.add h₀



theorem heat_sweep_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A z : α → ℝ} {x : ℝ} {v : α → L1} {u : L1} (hε : 0 < ε) (ha : 0 < a)
    (hA : Tendsto A l (𝓝 a)) (hv : Tendsto v l (𝓝 u)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => sweep (kernel ε (A i)) (v i) (z i)) l (𝓝 (sweep (kernel ε a) u x)) := by
  let m : ℝ → ℝ := fun t => 1 / √(4*π*ε*t)
  have hc : ContinuousAt m a := by unfold m; fun_prop (disch := positivity)
  refine sweep_limit (C := m a + 1) hv hz ?_ fun y =>
    heat_limit hε ha hA (hz.sub_const y)
  filter_upwards [hA.eventually_const_lt ha,
    (hc.tendsto.comp hA).eventually_lt_const (show m a < m a + 1 by linarith)] with i hi h
  exact ⟨heat_cont ε _, fun y => (heat_upper hε hi y).trans h.le⟩

theorem heatX_sweep_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A z : α → ℝ} {x : ℝ} {v : α → L1} {u : L1} (hε : 0 < ε) (ha : 0 < a)
    (hA : Tendsto A l (𝓝 a)) (hv : Tendsto v l (𝓝 u)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => sweep (kernelX ε (A i)) (v i) (z i)) l (𝓝 (sweep (kernelX ε a) u x)) := by
  refine sweep_limit (C := slopeCap ε a + 1) hv hz ?_ fun y =>
    heatX_limit hε ha hA (hz.sub_const y)
  filter_upwards [hA.eventually_const_lt ha, ((slopeCap_cont hε ha).tendsto.comp hA).eventually_lt_const
    (show slopeCap ε a < slopeCap ε a + 1 by linarith)] with i hi h
  exact ⟨heatX_cont ε _, fun y => (heatX_upper hε hi y).trans h.le⟩

end PeriodicFronts
