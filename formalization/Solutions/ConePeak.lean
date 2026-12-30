module
public import Solutions.ConeObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A right derivative bound at the maximum weighted field separation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {a b K M : ℝ} {Q P : ℝ → D d} {u v : ST}

def peakFn (f : ℝ → ℝ) (s : ℝ) := f s * exp (-112*s)

theorem peak_exists {f : ℝ → ℝ} (hf : ContinuousOn f (Ici a))
    (hb : ∀ t ∈ Ici a, |f t| ≤ M) (ha : 0 < |f a|) :
    ∃ b ∈ Ici a, ∀ t ∈ Ici a, |peakFn f t| ≤ |peakFn f b| := by
  have h₀ : 0 < |peakFn f a| := by rw [peakFn,abs_mul,abs_of_pos (exp_pos _)]; exact mul_pos ha (exp_pos _)
  have ht := (tendsto_exp_atBot.comp
    ((tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop_of_neg
      (by norm_num : (-112:ℝ)<0))).const_mul M
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((ht.eventually_lt_const h₀).and
    (eventually_ge_atTop a))
  have h₁ := (hT T le_rfl).2
  have hc : ContinuousOn (fun t => |peakFn f t|) (Icc a T) :=
    ((hf.mono Icc_subset_Ici_self).mul
      ((continuous_const.mul continuous_id').rexp.continuousOn)).abs
  obtain ⟨b,he,hb'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h₁) hc
  refine ⟨b,he.1,fun t ha' => ?_⟩
  rcases le_total t T with h|h
  · exact hb' (show t ∈ Icc a T from ⟨ha',h⟩)
  refine le_trans ?_ (hb' (left_mem_Icc.mpr h₁))
  rw [peakFn,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hb t ha') (exp_pos _).le).trans (hT t h).1.le

theorem peak_bound {f : ℝ → ℝ} {t : ℝ} (h : |peakFn f t| ≤ |peakFn f b|) :
    |f t| ≤ |f b| * exp (112*(t-b)) := by
  simp only [peakFn,abs_mul,abs_of_pos (exp_pos _)] at h
  rw [show 112*(t-b) = -112*b - -112*t by ring,exp_sub,← mul_div_assoc]
  exact (le_div_iff₀ (exp_pos _)).mpr h

theorem peak_sign {f : ℝ → ℝ} {v : ℝ} (ha : a ≤ b)
    (hmax : ∀ t ∈ Ici a, |peakFn f t| ≤ |peakFn f b|) (hp : 0 < f b)
    (hd : HasDerivAt f v b) : v ≤ 112*f b := by
  have hu : HasDerivAt (peakFn f) ((v - 112*f b)*exp (-112*b)) b :=
    (hd.mul (((hasDerivAt_id' b).const_mul (-112)).exp)).congr_deriv (by ring)
  have hh : (v - 112*f b)*exp (-112*b) ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp
      (hu.hasDerivWithinAt (s := Ioi b)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' := hmax t (ha.trans (le_of_lt ht))
    rw [abs_of_pos (show 0 < peakFn f b from mul_pos hp (exp_pos _))] at ht'
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_abs_self _).trans ht')) (sub_nonneg.mpr (le_of_lt ht))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hh (exp_pos _))

theorem cubic (hx : |x| ≤ 1/10) (hy : |y| ≤ 1/10) (h : 0 < x-y) :
    2*(x-y) ≤ R x - R y := by
  let X := x+3/50
  let Y := y+3/50
  have h₁ : X^2 ≤ (4/25)^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    unfold X
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),h₂]
  have h₂ : Y^2 ≤ (4/25)^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    unfold Y
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),h₂]
  have h₃ : 0 ≤ 1 - 10*(X^2+X*Y+Y^2) := by
    linarith only [h₁,h₂,sq_nonneg (X-Y)]
  have he : R x - R y - 2*(x-y) = (x-y)*(1-10*(X^2+X*Y+Y^2)) := by
    unfold X Y R
    ring
  exact sub_nonneg.mp ((mul_nonneg h.le h₃).trans he.ge)

end FieldCone
end PeriodicFronts
