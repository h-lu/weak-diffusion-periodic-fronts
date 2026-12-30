module
public import Solutions.ClassicalProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A primitive for comparing classical solutions

At each time integrate from a finite spatial origin and include the
accumulated flux there. The conservation identity recovers the time
derivative without passing spatial derivatives to infinity.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε a b t s : ℝ} {Y Z : ℝ → D d} {u v : ST} {f g : ℝ → ℝ}

def anchored (f : ℝ → ℝ) (x : ℝ) := ∫ z in (0 : ℝ)..x, f z

def anchorFlux (ε s : ℝ) (Y : ℝ → D d) (u : ST) (t : ℝ) :=
  ∫ r in s..t, boundaryFlux ε (coeff Y) u r 0

def primitive (ε s : ℝ) (Y : ℝ → D d) (u : ST) : ST := fun t x =>
  anchored (u t) x + anchorFlux ε s Y u t

theorem anchored_deriv (hf : Continuous f) (x : ℝ) :
    HasDerivAt (anchored f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem anchored_dist {q p : D d} (hf : Continuous f) (hg : Continuous g)
    (hq : f =ᵐ[volume] density q) (hp : g =ᵐ[volume] density p) (x : ℝ) :
    |anchored f x - anchored g x| ≤ dist q p := by
  have he := hq.sub hp
  have hi : Integrable (fun z => f z - g z) := (difference_integrable q p).congr he.symm
  rw [anchored,anchored,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),dist_data, ← integral_congr_ae
      (show (fun z => |f z-g z|) =ᵐ[volume] fun z => |density q z-density p z| from
        he.mono fun _ hz => congrArg abs hz)]
  have hh := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := fun z => f z - g z) (a := 0) (b := x) (μ := volume)
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans ((setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _)))

namespace HasProfile

theorem flux_int (hu : HasProfile ε Y u) (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (fun r => boundaryFlux ε (coeff Y) u r x) volume s t :=
  ((hu.flux_cont x).mono (ordConnected_Ioi.uIcc_subset hs ht)).intervalIntegrable

theorem flux_integral_deriv (hu : HasProfile ε Y u) (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z => ∫ r in s..z, boundaryFlux ε (coeff Y) u r x)
      (boundaryFlux ε (coeff Y) u t x) t :=
  intervalIntegral.integral_hasDerivAt_right (hu.flux_int hs ht x)
    ((hu.flux_cont x).stronglyMeasurableAtFilter isOpen_Ioi _ ht)
    ((hu.flux_cont x).continuousAt (Ioi_mem_nhds ht))

theorem primitive_time (hu : HasProfile ε Y u) (hs : 0 < s) (ht : s < t) (x : ℝ) :
    HasDerivAt (fun r => primitive ε s Y u r x) (boundaryFlux ε (coeff Y) u t x) t := by
  refine ((hu.flux_integral_deriv hs (hs.trans ht) x).const_add
    (anchored (u s) x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  have hr' : s < r := hr
  have he := hu.rectangle hs hr'.le x
  rw [intervalIntegral.integral_sub (hu.flux_int hs (hs.trans hr') x)
    (hu.flux_int hs (hs.trans hr') 0)] at he
  unfold primitive anchored anchorFlux
  linarith only [he]

theorem primitive_contact (hu : HasProfile ε Y u) (hs : 0 < s) (ht : s < t) (x : ℝ) :
    ContactDerivatives (primitive ε s Y u) t x (boundaryFlux ε (coeff Y) u t x)
      (u t) (spatialD u t x) :=
  ⟨hu.primitive_time hs ht x,Eventually.of_forall fun y =>
    (anchored_deriv (hu.profile.space (hs.trans ht)) y).add_const _,hu.dx _ (hs.trans ht) x⟩

theorem anchored_cont (hu : HasProfile ε Y u) :
    ContinuousOn (fun p : ℝ × ℝ => anchored (u p.1) p.2) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  rintro ⟨t,x⟩ ht
  have ht' : 0 < t := ht.1
  have hy := (hu.path.continuousAt (Ici_mem_nhds ht')).tendsto.comp
    (continuous_fst.tendsto (t,x))
  have hh := ((anchored_deriv (hu.profile.space ht') x).continuousAt.tendsto.comp
    (continuous_snd.tendsto (t,x)))
  have he := (tendsto_iff_dist_tendsto_zero.mp hy).add
    (tendsto_iff_dist_tendsto_zero.mp hh)
  rw [add_zero] at he
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually_const_lt ht'] with p hp
  refine (dist_triangle _ (anchored (u t) p.2) _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq]
  exact anchored_dist (hu.profile.space hp) (hu.profile.space ht') (hu.version _ hp)
    (hu.version _ ht') _

theorem anchorFlux_cont (hu : HasProfile ε Y u) (hs : 0 < s) :
    ContinuousOn (anchorFlux ε s Y u) (Ioi 0) :=
  fun _ ht => (hu.flux_integral_deriv hs ht 0).continuousAt.continuousWithinAt

theorem primitive_cont (hu : HasProfile ε Y u) (hs : 0 < s) :
    ContinuousOn (Function.uncurry (primitive ε s Y u)) (Icc s b ×ˢ (univ : Set ℝ)) :=
  (hu.anchored_cont.add (coefficient_cont (hu.anchorFlux_cont hs))).mono
    (fun _ h => ⟨hs.trans_le h.1.1,mem_univ _⟩)

theorem primitive_diff_bound (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hs : 0 < s) (b : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc s b, ∀ x, |primitive ε s Y u t x - primitive ε s Z v t x| ≤ C := by
  have hsub : Icc s b ⊆ Ioi 0 := fun _ h => hs.trans_le h.1
  have hi : ContinuousOn (fun t => dist (Y t) (Z t) +
      |anchorFlux ε s Y u t - anchorFlux ε s Z v t|) (Icc s b) :=
    ((continuous_dist.comp_continuousOn (hu.path.prodMk hv.path)).mono
      (hsub.trans Ioi_subset_Ici_self)).add
      (((hu.anchorFlux_cont hs).sub (hv.anchorFlux_cont hs)).abs.mono hsub)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hi
  refine ⟨C,fun t ht x => ?_⟩
  rw [primitive, primitive,add_sub_add_comm]
  have hp := hs.trans_le ht.1
  refine (abs_add_le _ _).trans ((add_le_add
    (anchored_dist (hu.profile.space hp) (hv.profile.space hp) (hu.version _ hp) (hv.version _ hp) x)
    le_rfl).trans ?_)
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC t ht)

end HasProfile
end PeriodicFronts
