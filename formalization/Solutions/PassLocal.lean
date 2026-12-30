module
public import Solutions.PassSize
public import Solutions.ReadingSupport
public import Solutions.ShapeClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Profile differences up to the two active crossings
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

abbrev weight : ℝ := 3/4
theorem weight_mem : weight ∈ Ioo (0:ℝ) 1 := by norm_num [weight]

structure View (d k K : ℝ) (g : ℝ → ℝ) (s r z : ℝ) : Prop where
  data : Reading d k K g s r z
  reg : RegularSlope g
  grad : ∀ x ∈ openLevels, |Mix.dx (Mix.density g) x| ≤ K

theorem primitive_sub (hg : ContinuousOn g openLevels) (hf : ContinuousOn f openLevels)
    (hx : x ∈ openLevels) : anchored (fun x => g x - f x) x = anchored g x-anchored f x :=
  intervalIntegral.integral_sub (level_integral hg hx) (level_integral hf hx)

theorem potential_sub (hg : ContinuousOn g openLevels) (hf : ContinuousOn f openLevels)
    (hx : x ∈ openLevels) :
    shapePotential (fun x => g x - f x) x = shapePotential g x-shapePotential f x := by
  have he : anchored (anchored (fun x => g x - f x)) x =
      anchored (fun x => anchored g x-anchored f x) x :=
    intervalIntegral.integral_congr fun _ hy => primitive_sub hg hf (level_segment hx hy)
  rw [shapePotential,he,primitive_sub (primitive_cont hg) (primitive_cont hf) hx,sub_mul]
  rfl

theorem power_upper (hk : 0 < k) (hx : x ∈ openLevels) (hb : k ≤ B x) :
    Mix.power weight x ≤ 1/k := by
  have he := Real.rpow_le_rpow_of_exponent_ge (B_pos hx) (B_le_one x)
    (show -(1:ℝ) ≤ -weight by norm_num [weight])
  rw [Real.rpow_neg (B_pos hx).le 1,Real.rpow_one,← one_div] at he
  exact he.trans (one_div_le_one_div_of_le hk hb)

namespace View
variable (a : View d k K g s r z) (b' : View d k K f t u w)
include a b'

theorem slice : Mix.Slice weight (fun x => g x-f x) :=
  (difference weight_mem.1 a.data a.reg b'.data b'.reg).1

theorem local_bound (hm : levelSize weight (fun x => g x-f x) ≤ M) (hx : x ∈ levels)
    (hb : k ≤ B x) :
    |g x-f x| ≤ 2*M*(1/k)/k ∧ |anchored g x-anchored f x| ≤ 2*M*(1/k) ∧
      |shapePotential g x-shapePotential f x| ≤ 8*M*(1/k) := by
  have h := a.slice b'
  have ho := levels_open hx
  have hk := a.data.pos
  have hn := (Mix.size_nonneg h.finite).trans hm
  have hp := power_upper hk ho hb
  have he (c : ℝ) (hc : 0 ≤ c) :
      c*levelSize weight (fun x => g x-f x)*Mix.power weight x ≤ c*M*(1/k) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm hc) hp (Mix.power_pos _ ho).le (mul_nonneg hc hn)
  have hg := a.reg.smooth.continuousOn
  have hf := b'.reg.smooth.continuousOn
  rw [← primitive_sub hg hf ho,← potential_sub hg hf ho]
  refine ⟨?_,(h.primitive_growth weight_mem ho).trans (he 2 (by norm_num)),
    (h.potential_growth weight_mem ho).trans (he 8 (by norm_num))⟩
  have hu := (h.density_growth weight_mem ho).trans (he 2 (by norm_num))
  rw [Mix.density,abs_mul,abs_of_pos (B_pos ho)] at hu
  rw [le_div_iff₀ hk,mul_comm]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans hu

theorem radii (hm : levelSize weight (fun x => g x-f x) ≤ M) :
    k*|r-u| ≤ |s-t|+8*M*(1/k) := by
  have he (x : ℝ) (hx : x ∈ levels) (hk : k ≤ B x) :
      |B x*(shapePotential g x-shapePotential f x)| ≤ 8*M*(1/k) := by
    rw [abs_mul,abs_of_pos (B_pos (levels_open hx))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (B_le_one x)).trans
      (a.local_bound b' hm hx hk).2.2
  rcases le_total u r with hu|hu
  · have hl := b'.data.observation
    have hh := a.data.support a.reg b'.data.level
    rw [shapeCost_eq _ _ (levels_open b'.data.level)] at hl hh
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    apply (mul_le_mul_of_nonneg_right b'.data.cut (sub_nonneg.mpr hu)).trans
    linarith only [hl,hh,le_abs_self (s-t),(abs_le.mp (he _ b'.data.level b'.data.cut)).1]
  have hl := a.data.observation
  have hh := b'.data.support b'.reg a.data.level
  rw [shapeCost_eq _ _ (levels_open a.data.level)] at hl hh
  rw [abs_sub_comm r,abs_of_nonneg (sub_nonneg.mpr hu)]
  apply (mul_le_mul_of_nonneg_right a.data.cut (sub_nonneg.mpr hu)).trans
  linarith only [hl,hh,neg_le_abs (s-t),(abs_le.mp (he _ a.data.level a.data.cut)).2]

theorem crossings (hm : levelSize weight (fun x => g x-f x) ≤ M) :
    k*|z-w| ≤ |r-u|+2*M*(1/k) := by
  have he : shapePosition g r w-shapePosition g r z =
      (r-u)*w + (anchored g w-anchored f w) := by
    rw [a.data.crossing,← b'.data.crossing,shapePosition,shapePosition]
    ring
  have hh : |shapePosition g r w-shapePosition g r z| ≤ |r-u|+2*M*(1/k) := by
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg b'.data.level.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) b'.data.level.2.le)
      (a.local_bound b' hm b'.data.level b'.data.cut).2.1
  rcases le_total z w with hl|hl
  · rw [abs_sub_comm z,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (a.data.lower_secant a.reg a.data.level b'.data.level hl).trans
      ((le_abs_self _).trans hh)
  rw [abs_sub_comm] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (a.data.lower_secant a.reg b'.data.level a.data.level hl).trans
    ((le_abs_self _).trans hh)

end View

end Passage

end PeriodicFronts
