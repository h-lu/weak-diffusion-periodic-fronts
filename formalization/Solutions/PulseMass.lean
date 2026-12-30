module
public import Solutions.PointTrace
public import Solutions.FullProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass deficit on a symmetric finite interval and detection at every phase
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {q₁ q₂ : D d} {f g : ℝ → ℝ}

/-- The orientation is retained even when the radius is negative. -/
def missing (q : D d) (r : ℝ) : ℝ := r - ∫ z in (d-r)..(d+r), density q z

theorem int_density (q : D d) (a b : ℝ) : IntervalIntegrable (density q) volume a b := by
  have hi : Integrable (fun x => density q x - ref x) := by
    refine ((excess_integrable q).sub ref_excess_integrable).congr ?_
    exact Eventually.of_forall fun x => by simp
  have hh := (intervalIntegrable_iff.mpr (hi.integrableOn (s := uIoc a b))).add
    (ref_cont.intervalIntegrable a b)
  simpa only [sub_add_cancel] using hh

theorem missing_eq {q : D d} (hf : f =ᵐ[volume] density q) (r : ℝ) :
    missing q r = r - (anchored f (d+r) - anchored f (d-r)) := by
  have h (x : ℝ) : anchored f x = anchored (density q) x :=
    intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hf)
  rw [h,h,missing,anchored,anchored]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (int_density q 0 (d-r)) (int_density q (d-r) (d+r))
  linarith only [he]

theorem missing_sub (q p : D d) (r : ℝ) :
    missing q r - missing p r =
      ∫ z in (d-r)..(d+r), density p z - density q z := by
  rw [missing,missing,sub_sub_sub_cancel_left,intervalIntegral.integral_sub
    (int_density p _ _) (int_density q _ _)]

theorem missing_dist (q p : D d) (r : ℝ) :
    |missing q r - missing p r| ≤ dist q p := by
  rw [missing_sub,dist_comm,dist_data]
  have he := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := fun z => density p z-density q z) (a := d-r) (b := d+r) (μ := volume)
  simp only [Real.norm_eq_abs] at he
  exact he.trans ((setIntegral_le_integral (difference_integrable p q).abs
    (Eventually.of_forall fun _ => abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem anchor_dist (q p : D d) (r : ℝ) :
    |anchored (density q) r - anchored (density p) r| ≤ dist q p := by
  rw [anchored,anchored,← intervalIntegral.integral_sub (int_density q _ _)
    (int_density p _ _),dist_data]
  have he := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := fun z => density q z-density p z) (a := 0) (b := r) (μ := volume)
  simp only [Real.norm_eq_abs] at he
  exact he.trans ((setIntegral_le_integral (difference_integrable q p).abs
    (Eventually.of_forall fun _ => abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem anchor_cont (d : ℝ) :
    Continuous (fun p : D d × ℝ => anchored (density p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨q,r⟩
  have hc : Continuous (anchored (density q)) :=
    intervalIntegral.continuous_primitive (int_density q) 0
  have he := (tendsto_iff_dist_tendsto_zero.mp (continuous_fst.tendsto (q,r))).add
    (tendsto_iff_dist_tendsto_zero.mp ((hc.comp continuous_snd).tendsto (q,r)))
  rw [add_zero] at he
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he
  refine (dist_triangle _ (anchored (density q) p.2) _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq]
  exact anchor_dist p.1 q _

theorem missing_cont (d : ℝ) : Continuous (Function.uncurry (missing (d := d))) := by
  let l : D d × ℝ → D d × ℝ := fun p => (p.1,d-p.2)
  let r : D d × ℝ → D d × ℝ := fun p => (p.1,d+p.2)
  have hl : Continuous l := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hr : Continuous r := continuous_fst.prodMk (continuous_const.add continuous_snd)
  exact (continuous_snd.sub (((anchor_cont d).comp hr).sub
    ((anchor_cont d).comp hl))).congr (fun p => (missing_eq (q := p.1)
      (Filter.EventuallyEq.rfl) p.2).symm)

theorem missing_rate (hf : Continuous f) (hq : f =ᵐ[volume] density q₁) (r : ℝ) :
    HasDerivAt (missing q₁) (1 - (f (d+r) + f (d-r))) r := by
  rw [funext (missing_eq hq)]
  have ha := (anchored_deriv hf (d+r)).comp r ((hasDerivAt_id' r).const_add d)
  have hb := (anchored_deriv hf (d-r)).comp r ((hasDerivAt_id' r).const_sub d)
  exact ((hasDerivAt_id' r).fun_sub (ha.fun_sub hb)).congr_deriv (by ring)

theorem vanishes (hn : FullProfile ε Y n) (t r : ℝ) :
    missing (base (Y t)) r = 0 := by
  have hh : ∀ z, HasDerivAt (missing (base (Y t))) 0 z := by
    intro z
    exact (missing_rate (hn.space t).continuous (hn.version t) z).congr_deriv
      (by rw [hn.symm]; ring)
  have he := slope_bound (g := fun _ => 0) hh (C := 0) (by simp) 0 r
  simpa only [show missing (base (Y t)) 0 = 0 by simp [missing],sub_zero,zero_mul,
    abs_nonpos_iff] using he

theorem tendsto_zero (hn : FullProfile ε Y n) (p : X d) :
    Tendsto (missing (base p)) atTop (𝓝 0) := by
  have hi : Integrable (deltaN (Y 0) p) := difference_integrable _ _
  have hl : Tendsto (fun r : ℝ => d-r) atTop atBot := by
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [eventually_ge_atTop (d-a)] with r hr
    linarith
  have hr : Tendsto (fun r : ℝ => d+r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a-d)] with r hr
    linarith
  have he := intervalIntegral_tendsto_integral hi hl hr
  rw [zero_integral] at he
  refine he.congr (fun r => ?_)
  unfold deltaN
  rw [← missing_sub,vanishes hn,sub_zero]

theorem detect (hn : FullProfile ε Y n) (hf : ContDiff ℝ 2 f)
    (hp : f =ᵐ[volume] density (base p)) (r : ℝ) (hr : 0 < r) :
    missing (base p) r ≤ 4*r*distH p Y := by
  apply (div_le_iff₀' (by positivity : 0 < 4*r)).mp
  apply le_ciInf
  intro t
  have hh (x : ℝ) : |1-(f (d+x)+f (d-x))| ≤ 4*hDist p (Y t) := by
    have he (z : ℝ) := (point_gap hf ((hn.space t).of_le (by simp))
      hp (hn.version t) z).1
    have hl := abs_le.mp (he (d-x))
    have hu := abs_le.mp (he (d+x))
    rw [hn.symm] at hl
    unfold hDist
    rw [abs_le]
    constructor <;> linarith [hl.1,hl.2,hu.1,hu.2,
      abs_nonneg (field (base p) - field (base (Y t)))]
  have he := slope_bound (missing_rate hf.continuous hp) hh 0 r
  rw [show missing (base p) 0 = 0 by simp [missing],sub_zero,sub_zero,abs_of_pos hr] at he
  rw [div_le_iff₀ (by positivity : 0 < 4*r)]
  linarith only [he,le_abs_self (missing (base p) r)]

end Pulse
end PeriodicFronts
