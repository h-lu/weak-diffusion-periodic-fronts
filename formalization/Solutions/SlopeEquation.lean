module
public import Solutions.StripProducts
public import Solutions.ScalarOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The classical evolution of the spatial derivative

The linearized divergence equation is obtained by differentiating the
restarted formula in space. Only time continuity of the field is used.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d t T : ℝ} {A E : ℝ → ℝ} {u : ST} {Y : ℝ → D d}

def fluxDD (A : ℝ → ℝ) (u : ST) : ST := fun t x =>
  A t * ((1 - 2 * u t x) * spatialD (spatialD u) t x -
    2 * (spatialD u t x * spatialD u t x))

theorem SpatialRegular.fluxD_deriv (hu : SpatialRegular u) (A : ℝ → ℝ) :
    SpatialDeriv (fluxD A u (spatialD u)) (fluxDD A u) := by
  intro t ht x
  have h₁ := ((hu.dx t ht x).const_mul 2).const_sub 1
  exact ((h₁.mul (hu.dxx t ht x)).const_mul (A t)).congr_deriv (by unfold fluxDD; ring)

theorem SpatialRegular.fluxDD_strips (hu : SpatialRegular u) (hA : ContinuousOn A (Ioi 0)) :
    OnStrips (fluxDD A u) :=
  (OnStrips.coeff hA).mul ((((OnStrips.const 1).sub ((OnStrips.const 2).mul hu.zero)).mul
    hu.two).sub ((OnStrips.const 2).mul (hu.one.mul hu.one)))

theorem SpatialRegular.fluxDD_increments (hu : SpatialRegular u) (hA : ContinuousOn A (Ioi 0)) :
    FluxIncrements (spatialD (spatialD u)) (fluxDD A u) := by
  let w := spatialD (spatialD u)
  have h₁ := (hu.one.lip_of_deriv hu.dx).increments w
  have h₂ := (hu.two.lip_of_deriv hu.dxx).increments w
  have hx := (OnStrips.const 1).sub ((OnStrips.const 2).mul hu.zero)
  have hy := (OnStrips.const 2).mul (hu.one.mul hu.one)
  have hi := (FluxIncrements.const w 1).sub
    ((FluxIncrements.const w 2).mul h₁ (OnStrips.const 2) hu.zero)
  have hj := (FluxIncrements.const w 2).mul (h₂.mul h₂ hu.one hu.one)
    (OnStrips.const 2) (hu.one.mul hu.one)
  exact (FluxIncrements.coeff w A).mul
    ((hi.mul (FluxIncrements.self w) hx hu.two).sub hj)
    (OnStrips.coeff hA) ((hx.mul hu.two).sub hy)

theorem Restarts.slope_restarts (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) :
    Restarts ε (spatialD u) (fluxD A u (spatialD u)) :=
  he.deriv hε hu.zero (flux_strips hA hu.zero) hu.one (fluxD_strips hA hu.zero hu.one)
    hu.dx (flux_deriv _ hu.dx)

theorem Restarts.slope_regular (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) :
    SpatialRegular (spatialD u) := by
  have hr := he.slope_restarts hε hA hu
  have hd := hu.fluxDD_strips hA
  have hv := hr.deriv hε hu.one (fluxD_strips hA hu.zero hu.one) hu.two hd hu.dxx
    (hu.fluxD_deriv _)
  obtain ⟨h₁,h₂⟩ := hv.smooth hε hu.two hd (hu.fluxDD_increments hA)
  exact ⟨hu.one,hu.two,h₁,hu.dxx,h₂⟩

theorem Restarts.slope_time (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun r => spatialD u r x)
      (fluxDD A u t x + ε * spatialD (spatialD (spatialD u)) t x) t :=
  (he.slope_restarts hε hA hu).classical_of_flux hε (he.slope_regular hε hA hu)
    (fluxD_strips hA hu.zero hu.one) (hu.fluxDD_strips hA) (hu.fluxD_deriv _) ht x

theorem Restarts.slope_contact (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : SpatialRegular u) (ht : 0 < t) (x : ℝ) :
    ContactDerivatives (spatialD u) t x
      (fluxDD A u t x + ε * spatialD (spatialD (spatialD u)) t x)
      (spatialD (spatialD u) t) (spatialD (spatialD (spatialD u)) t x) :=
  ⟨he.slope_time hε hA hu ht x,Eventually.of_forall (hu.dxx _ ht),
    (he.slope_regular hε hA hu).dxx _ ht x⟩

theorem Plan.Prescribed.slope_linear (h : Prescribed ε E Y) (hε : 0 < ε) (hT : 0 < T) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      LinearAt ε M C (spatialD (scalarN ε Y)) t x := by
  obtain ⟨L,hL,hl⟩ := h.slope hε hT
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  have hM := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr hT.le))
  let v := scalarN ε Y
  refine ⟨M,2*M*L,hM,by positivity,?_⟩
  intro t ht x
  have ha := hm t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs] at ha
  refine ⟨_,_,_,coeff Y t*(1-2*v t x),-2*coeff Y t*spatialD v t x,
    (h.restarts hε).slope_contact hε h.coeff_cont (h.regular hε) ht.1 x,?_,?_,?_⟩
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ha
    obtain ⟨h₁,h₂⟩ := h.bounds hε ht.1 x
    unfold v
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hl t ht x)
      (abs_nonneg _) (by positivity)
  unfold fluxDD v
  ring

end PeriodicFronts
