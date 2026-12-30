module
public import Solutions.PrescribedFlow
public import Solutions.PrimitiveEstimate
import Mathlib.Tactic.Linarith

/-!
# Boundary flux at infinity and the observation of the scalar equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts.HasProfile
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε d s t : ℝ} {Y : ℝ → D d} {u : ST}

theorem ends (hu : HasProfile ε Y u) (hr : SpatialRegular u) (ht : 0 < t) :
    Tendsto (u t) atBot (𝓝 0) ∧ Tendsto (u t) atTop (𝓝 1) := by
  obtain ⟨L,_,hL⟩ := hr.one.uniform ht
  exact ends_of_density (hu.version t ht) (slope_bound (hu.dx t ht) hL)

theorem slope_ends (hu : HasProfile ε Y u) (hr : SpatialRegular u) (ht : 0 < t) :
    Tendsto (spatialD u t) atBot (𝓝 0) ∧ Tendsto (spatialD u t) atTop (𝓝 0) := by
  obtain ⟨L,_,hL⟩ := hr.two.uniform ht
  have hh := slope_bound (hu.dxx t ht) hL
  obtain ⟨hl,hg⟩ := hu.ends hr ht
  exact ⟨slope_at_end (fun a => tendsto_atBot_add_const_right _ a tendsto_id) (hu.dx t ht) hh hl,
    slope_at_end (fun a => tendsto_atTop_add_const_right _ a tendsto_id) (hu.dx t ht) hh hg⟩

theorem flux_ends (hu : HasProfile ε Y u) (hr : SpatialRegular u) (ht : 0 < t) :
    Tendsto (boundaryFlux ε (coeff Y) u t) atBot (𝓝 0) ∧
    Tendsto (boundaryFlux ε (coeff Y) u t) atTop (𝓝 0) := by
  obtain ⟨hl,hg⟩ := hu.ends hr ht
  obtain ⟨hl',hg'⟩ := hu.slope_ends hr ht
  constructor
  · simpa only [boundaryFlux,flux,zero_mul,mul_zero,add_zero] using!
      ((hl.mul (hl.const_sub 1)).const_mul (coeff Y t)).add (hl'.const_mul ε)
  simpa only [boundaryFlux,flux,sub_self,mul_zero,add_zero] using!
    ((hg.mul (hg.const_sub 1)).const_mul (coeff Y t)).add (hg'.const_mul ε)

theorem observation (hu : HasProfile ε Y u) (hr : SpatialRegular u) (hs : 0 < s)
    (ht : s ≤ t) : observe (Y t) - observe (Y s) = 4 * anchorFlux ε s Y u t := by
  have hv := boundaryFlux_strips hu.coeff_cont hr ε
  have hh := boundaryFlux_integral_limit hs ht hv (fun _ h => (hu.flux_ends hr h).1)
  have hj := (hu.anchored_left (hs.trans_le ht)).sub (hu.anchored_left hs)
  have he := hh.sub_const (anchorFlux ε s Y u t)
  have ha : Tendsto (fun x => anchored (u t) x - anchored (u s) x) atBot
      (𝓝 (0 - anchorFlux ε s Y u t)) := by
    refine he.congr' (Eventually.of_forall fun x => ?_)
    dsimp only [anchored]
    rw [hu.rectangle hs ht,intervalIntegral.integral_sub
      (hu.flux_int hs (hs.trans_le ht) x) (hu.flux_int hs (hs.trans_le ht) 0)]
    rfl
  linarith only [tendsto_nhds_unique hj ha]

theorem observer_deriv (hu : HasProfile ε Y u) (hr : SpatialRegular u) (ht : 0 < t) :
    HasDerivAt (fun s => observe (Y s)) (4 * boundaryFlux ε (coeff Y) u t 0) t := by
  have hs := half_pos ht
  apply (((hu.flux_integral_deriv hs ht 0).const_mul 4).add_const
    (observe (Y (t/2)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with r hr'
  exact sub_eq_iff_eq_add.mp (hu.observation hr hs (le_of_lt hr'))

end PeriodicFronts.HasProfile
