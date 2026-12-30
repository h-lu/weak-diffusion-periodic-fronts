module
public import Solutions.BoundedComparison
import Mathlib.Tactic.Linarith

/-!
# Classical densities with only D-continuity at their starting time

No spatial derivative bound uniform in x is imposed. This is important
for the compatibility assertion for all complete classical solutions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t s : ℝ} {Y : ℝ → D d} {u : ST}

def coeff (Y : ℝ → D d) (t : ℝ) := F (field (Y t))

structure HasProfile (ε : ℝ) (Y : ℝ → D d) (u : ST) : Prop where
  path : ContinuousOn Y (Ici 0)
  profile : OnStrips u
  version : ∀ t : ℝ, 0 < t → u t =ᵐ[volume] density (Y t)
  range : ∀ t : ℝ, 0 < t → ∀ x, u t x ∈ Icc (0 : ℝ) 1
  dx : SpatialDeriv u (spatialD u)
  dxx : SpatialDeriv (spatialD u) (spatialD (spatialD u))
  slope_cont : ContinuousOn (Function.uncurry (spatialD u)) (Ioi 0 ×ˢ (univ : Set ℝ))
  rate_cont : ContinuousOn (Function.uncurry (pdeRate ε (coeff Y) u))
    (Ioi 0 ×ˢ (univ : Set ℝ))
  time : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r => u r x) (pdeRate ε (coeff Y) u t x) t

def FollowsField (η : ℝ) (Y : ℝ → D d) : Prop :=
  ∀ t : ℝ, 0 < t → HasDerivAt (fun r => field (Y r)) (feedback (Y t)/η) t

theorem evolveN_hasProfile (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    HasProfile ε (evolveD hε hη q) (evolveN hε hη q) := by
  have hu := evolveN_regular hε hη q
  exact ⟨(evolveD_mild hε hη q).2.1,hu.zero,fun _ ht => evolveN_ae hε hη q ht,
    fun _ ht => evolveN_range hε hη q ht,hu.dx,hu.dxx,hu.one.cont,
    hu.pdeRate_cont ε ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self),
    fun _ ht => evolveN_time hε hη q ht⟩

set_option maxHeartbeats 800000 in
theorem ClassicalOn.translated {Z : ℝ → X d} (hz : ClassicalOn ε η univ Z) (s : ℝ) :
    (∃ u, HasProfile ε (fun r => base (Z (s+r))) u) ∧
      FollowsField η (fun r => base (Z (s+r))) := by
  obtain ⟨hc,_,he,n,hn,hx,_,hw,ht⟩ := hz
  have hu := fun r => ht r (mem_univ _)
  let v : ST := fun r => n (s+r)
  let P : ℝ × ℝ → ℝ × ℝ := fun p => (s+p.1,p.2)
  have hp : Continuous P := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hsub : MapsTo P (Ioi 0 ×ˢ (univ : Set ℝ)) (univ ×ˢ univ) :=
    fun _ _ => ⟨mem_univ _,mem_univ _⟩
  have hv : ∀ r : ℝ, ContDiff ℝ 2 (v r) := fun r => (hu (s+r)).2.1
  have hr : ∀ r x : ℝ, v r x ∈ Icc (0 : ℝ) 1 := fun r x =>
    ((hu (s+r)).2.2.2.2 x).1
  refine ⟨⟨v,⟨?_,⟨hn.comp hp.continuousOn hsub,?_⟩,fun r _ => (hu (s+r)).1,
    fun r _ => hr r,?_,?_,hx.comp hp.continuousOn hsub,hw.comp hp.continuousOn hsub,?_⟩⟩,?_⟩
  · have hc' := (continuousOn_univ.mp hc).comp ((continuous_const (y := s)).add continuous_id')
    exact ((continuous_base d).comp hc').continuousOn
  · exact fun _ _ _ => ⟨1,zero_le_one,fun t _ x => (abs_of_nonneg (hr t x).1).le.trans (hr t x).2⟩
  · exact fun t _ x => ((hv t).differentiable (by norm_num) x).hasDerivAt
  · intro t _ x
    have h : ContDiff ℝ 1 (deriv (v t)) := (hv t).deriv'
    exact (h.differentiable (by norm_num) x).hasDerivAt
  · intro t _ x
    exact ((hu (s+t)).2.2.2.2 x).2.comp_const_add s t
  exact fun t _ => (he (s+t) (mem_univ _)).comp_const_add s t

namespace HasProfile

theorem coeff_cont (hu : HasProfile ε Y u) : ContinuousOn (coeff Y) (Ioi 0) :=
  continuousOn_const.mul ((continuous_field d).comp_continuousOn (hu.path.mono Ioi_subset_Ici_self))

theorem flux_cont (hu : HasProfile ε Y u) (x : ℝ) :
    ContinuousOn (fun t => boundaryFlux ε (coeff Y) u t x) (Ioi 0) := by
  have hs := hu.slope_cont.comp (f := fun t => (t,x))
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,mem_univ _⟩)
  exact (show ContinuousOn (fun t => flux (coeff Y) u t x) (Ioi 0) from
    fun _ ht => ((flux_strips hu.coeff_cont hu.profile).time ht x).continuousWithinAt).add
      (continuousOn_const.mul hs)

theorem flux_space (hu : HasProfile ε Y u) :
    SpatialDeriv (boundaryFlux ε (coeff Y) u) (pdeRate ε (coeff Y) u) := by
  intro t ht x
  exact (flux_deriv _ hu.dx t ht x).add ((hu.dxx t ht x).const_mul ε)

theorem rectangle (hu : HasProfile ε Y u) (hs : 0 < s) (ht : s ≤ t) (x : ℝ) :
    (∫ z in (0 : ℝ)..x, u t z) - (∫ z in (0 : ℝ)..x, u s z) =
    ∫ r in s..t, boundaryFlux ε (coeff Y) u r x - boundaryFlux ε (coeff Y) u r 0 := by
  rcases le_total 0 x with hx|hx
  · exact rectangle_balance hs ht hx hu.profile hu.rate_cont hu.time hu.flux_space
  rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0,
    neg_sub_neg, ← neg_sub, rectangle_balance hs ht hx hu.profile hu.rate_cont hu.time hu.flux_space,
    ← intervalIntegral.integral_neg]
  simp only [neg_sub]

end HasProfile
end PeriodicFronts
