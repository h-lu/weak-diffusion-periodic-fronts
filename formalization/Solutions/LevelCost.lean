module
public import Solutions.MiddleRange
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass to the left of an inverse point with its boundary correction
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def levelCost (p : X d) (y : ℝ) :=
  4 * cumulative p (d - stateQ p y) + 2 * (1-y) * stateQ p y

theorem FullProfile.cumulative_plane (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t x : ℝ) :
    HasFDerivAt (Function.uncurry (fun s => cumulative (Y s)))
      (twoPartials (F (electric Y t)*(n t x*(1-n t x))+ε*deriv (n t) x) (n t x)) (t,x) := by
  have hn := h.smooth.continuous
  have hv : Continuous (fun z : ℝ × ℝ => deriv (n z.1) z.2) := by
    have he (z : ℝ × ℝ) : deriv (n z.1) z.2 = fderiv ℝ (Function.uncurry n) z (0,1) :=
      (deriv_space_component (f := Function.uncurry n) (h.smooth.differentiable (by simp) z)).deriv
    simp_rw [he]
    exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  refine (strict_of_partials (p := (t,x)) (w := n)
    (v := fun t x => F (electric Y t)*(n t x*(1-n t x))+ε*deriv (n t) x)
    (u := fun s => cumulative (Y s)) (Eventually.of_forall fun z =>
      h.cumulative_time hc hε hη z.1 z.2) (Eventually.of_forall fun z =>
      h.cumulative_space z.1 z.2) ?_ hn.continuousAt).hasFDerivAt
  exact (((continuous_const.mul (hc.field_cont.comp continuous_fst)).mul
    (hn.mul (continuous_const.sub hn))).add (continuous_const.mul hv)).continuousAt

theorem FullProfile.cost_deriv (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => levelCost (Y s) y)
      (B y * F (electric Y t) + 2*ε*stateP (Y t) y) t := by
  let Q := quantile d n
  let v := deriv (fun s => Q s y) t
  have hg : HasDerivAt (fun s => Q s y) v t :=
    ((h.quantile_time t hy).differentiableAt (by simp)).hasDerivAt
  have hd := (h.cumulative_plane hc hε hη t (d-Q t y)).comp_hasDerivAt
    (f := fun s => (s,d-Q s y)) t (HasDerivAt.prodMk (hasDerivAt_id' t) (hg.const_sub d))
  refine (((hd.const_mul 4).fun_add (hg.const_mul (2*(1-y)))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by rw [levelCost,h.stateQ_eq]; rfl)).congr_deriv ?_
  have he : 2*n t (d + Q t y)-1 = y := h.level_quantile t hy
  rw [twoPartials_apply,h.symm,slope_symmetric ((h.space t).differentiable (by simp)) (h.symm t),
    h.stateP_eq _ hy,h.pressure_eq _ hy,B,show n t (d+Q t y) = (y+1)/2 by linarith only [he]]
  unfold Q
  ring

theorem FullProfile.radius_deriv (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (stateR ∘ Y) (F (electric Y t)+2*ε*stateP (Y t) 0) t := by
  rw [h.stateP_eq _ (levels_open zero_level)]
  refine (h.centre_rate hc hε hη t).congr_of_eventuallyEq ?_
  rw [← h.shift_eq]
  exact Eventually.of_forall fun s => h.stateR_eq s

theorem FullProfile.cost_nonneg (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ levels) :
    0 ≤ levelCost (Y t) y := by
  have hw := h.weighted_slope_integral t hy
  have hi : 0 ≤ -leftPrimitive Y n t y := by
    rw [← hw.2]
    exact setIntegral_nonneg measurableSet_Ico (fun z hz => mul_nonneg (sub_nonneg.mpr hz.2.le)
      (h.slope_pos _ (levels_open ⟨hy.1.trans hz.1,hz.2⟩)).le)
  rw [levelCost,h.stateQ_eq,h.cumulative_eq]
  apply add_nonneg
  · unfold leftPrimitive at hi
    linarith
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy.2.le)) (h.quantile_nn t hy)

theorem FullProfile.cost_le (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) (a : ℝ) :
    levelCost (Y t) y ≤ 4*cumulative (Y t) (d-a) + 2*(1-y)*a := by
  let f (u : ℝ) := 4 * cumulative (Y t) (d-u) + 2*(1-y)*u
  have hd (x : ℝ) : HasDerivAt f (2*(levelFn d n t x - y)) x := by
    refine ((((h.cumulative_space t (d-x)).comp_const_sub d x).const_mul 4).fun_add
      ((hasDerivAt_id' x).const_mul (2*(1-y)))).congr_deriv ?_
    rw [h.symm,levelFn]
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let b := quantile d n t y
  rw [levelCost,h.stateQ_eq]
  change f b ≤ f a
  have he : levelFn d n t b = y := h.level_quantile t hy
  rcases lt_trichotomy a b with hab|hab|hab
  · have hu := rate_upper (f := f) (H := 0) hab hc.continuousOn fun x hx =>
      ⟨_,hd x,by linarith only [h.level_inc t hx.2,he]⟩
    linarith
  · exact (congrArg f hab).symm.le
  have hu := rate_lower (f := f) (H := 0) hab hc.continuousOn fun x hx =>
    ⟨_,hd x,by linarith only [h.level_inc t hx.1,he]⟩
  linarith

theorem FullProfile.cost_upper (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    levelCost (Y t) y ≤ stateR (Y t) := by
  simpa only [sub_zero,mul_zero,add_zero,stateR] using h.cost_le t hy 0

end PeriodicFronts

