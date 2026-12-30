module
public import Solutions.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The differentiated equation for the physical front

The derivative satisfies a linear divergence-form equation. Its coefficient
has a spatial Lipschitz bound by the first regularization step.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology ContDiff
set_option autoImplicit false
variable {ε η d s t : ℝ} {u v w g : ST} {A : ℝ → ℝ}

def SpatialDeriv (u w : ST) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (u t) (w t x) x

theorem OnStrips.lip_of_deriv (hw : OnStrips w) (hd : SpatialDeriv u w) : SpatialLip u := by
  intro a b ha
  obtain ⟨M,hM,hm⟩ := hw.bounded a b ha
  exact ⟨M,hM,fun t ht => slope_bound (hd t (ha.trans_le ht.1)) (hm _ ht)⟩

theorem Restarts.deriv (he : Restarts ε u v) (hε : 0 < ε)
    (hu : OnStrips u) (hv : OnStrips v) (hw : OnStrips w) (hg : OnStrips g)
    (hd : SpatialDeriv u w) (hd' : SpatialDeriv v g) : Restarts ε w g := by
  intro s t hs ht x
  have hh := (hd (s+t) (add_pos hs ht) x).unique
    (he.gradient hε hu hv (hg.lip_of_deriv hd') hs ht x)
  obtain ⟨C,_,hc⟩ := hu.uniform hs
  obtain ⟨D,_,hD⟩ := hw.uniform hs
  rw [hh, heat_deriv_comm hε ht (hd s hs) (hw.space hs) hc hD]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' := add_pos hs hr.1
  obtain ⟨C',_,hc'⟩ := hv.uniform hr'
  obtain ⟨D',_,hD'⟩ := hg.uniform hr'
  exact (heatX_deriv hε (sub_pos.mpr hr.2) (hv.space hr') hc' x).unique
    (sweep_deriv_right (heatX_int hε (sub_pos.mpr hr.2)) (hd' _ hr') (hg.space hr') hc' hD' x)

def fluxD (A : ℝ → ℝ) (u w : ST) : ST := fun t x =>
  A t * ((1-2*u t x)*w t x)

theorem flux_deriv (A : ℝ → ℝ) (hd : SpatialDeriv u w) :
    SpatialDeriv (flux A u) (fluxD A u w) := by
  intro t ht x
  have h := hd t ht x
  exact (((h.mul (h.const_sub 1)).const_mul (A t))).congr_deriv (by unfold fluxD; ring)

theorem fluxD_strips (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u) (hw : OnStrips w) :
    OnStrips (fluxD A u w) := by
  refine ⟨(coefficient_cont hA).mul
    ((continuousOn_const.sub (continuousOn_const.mul hu.cont)).mul hw.cont), ?_⟩
  intro a b ha
  obtain ⟨K,hK,hk⟩ := coefficient_bdd hA ha b
  obtain ⟨C,hC,hc⟩ := hu.bounded a b ha
  obtain ⟨D,hD,hd⟩ := hw.bounded a b ha
  refine ⟨K*((1+2*C)*D), by positivity, fun t ht x => ?_⟩
  have hh : |1-2*u t x| ≤ 1+2*C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hc t ht x]
  simp only [fluxD,abs_mul]
  exact mul_le_mul (hk t ht) (mul_le_mul hh (hd t ht x) (abs_nonneg _) (by positivity))
    (by positivity) hK

theorem fluxD_increments (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u)
    (hw : OnStrips w) (hd : SpatialDeriv u w) :
    FluxIncrements w (fluxD A u w) := by
  intro a b ha
  obtain ⟨K,hK,hk⟩ := coefficient_bdd hA ha b
  obtain ⟨C,hC,hc⟩ := hu.bounded a b ha
  obtain ⟨D,hD,hh⟩ := hw.bounded a b ha
  refine ⟨K * (1+2*C+2*D*D), by positivity, fun t ht x y => ?_⟩
  have hi : |1-2*u t y| ≤ 1+2*C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hc t ht y]
  have hj := slope_bound (hd t (ha.trans_le ht.1)) (hh t ht) x y
  rw [fluxD,fluxD,← mul_sub,abs_mul, mul_assoc K]
  refine mul_le_mul (hk t ht) ?_ (abs_nonneg _) hK
  rw [show (1-2*u t y)*w t y - (1-2*u t x)*w t x =
    (1-2*u t y)*(w t y-w t x) - 2*w t x*(u t y-u t x) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hh t ht x) (by norm_num : (0 : ℝ) ≤ 2))
      hj (abs_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_nonneg (show 0 ≤ 2*D*D by positivity) (abs_nonneg (w t y - w t x)),
    mul_nonneg (show 0 ≤ 1+2*C by positivity) (abs_nonneg (y-x))]

structure SpatialRegular (u : ST) : Prop where
  zero : OnStrips u
  one : OnStrips (spatialD u)
  two : OnStrips (spatialD (spatialD u))
  dx : SpatialDeriv u (spatialD u)
  dxx : SpatialDeriv (spatialD u) (spatialD (spatialD u))

theorem Restarts.spatialRegular (he : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u) : SpatialRegular u := by
  have hv := flux_strips hA hu
  obtain ⟨hw,hd⟩ := he.smooth hε hu hv (flux_increments hA hu)
  have hg := fluxD_strips hA hu hw
  have hr := he.deriv hε hu hv hw hg hd (flux_deriv A hd)
  obtain ⟨hw',hd'⟩ := hr.smooth hε hw hg (fluxD_increments hA hu hw hd)
  exact ⟨hu,hw,hw',hd,hd'⟩

theorem evolveN_regular (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    SpatialRegular (evolveN hε hη q) :=
  (evolveN_restarts hε hη q).spatialRegular hε
    ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self) (evolveN_strips hε hη q)


theorem SpatialRegular.contDiff (h : SpatialRegular u) (ht : 0 < t) : ContDiff ℝ 2 (u t) := by
  change ContDiff ℝ (1+1) _
  rw [contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
  exact ⟨fun x => (h.dx t ht x).differentiableAt,by simp,
    fun x => (h.dxx t ht x).differentiableAt, h.two.space ht⟩

end PeriodicFronts
