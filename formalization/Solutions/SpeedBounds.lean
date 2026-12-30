module
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Algebraic bounds for the true two-branch speed and the observation band
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
variable {w m p : ℝ → ℝ} {s : ℝ}

/-- The point one third of the way from the lower to the upper fold. -/
def early : ℝ := sLow + (sHigh-sLow)/3

theorem early_mem : early ∈ Ioo sLow sHigh := by
  unfold early
  constructor <;> linarith [band_order]

theorem inv_root : 79/250 < 1/√10 ∧ 1/√10 < 317/1000 := by
  have hp : 0 < √10 := by positivity
  have hl : 79/25 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hh : √10 < 3163/1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> field_simp <;> linarith

theorem two_inv_root : (2:ℝ)/√10 = 2*(1/√10) := by ring

theorem band_sizes : 5*(sHigh-sLow) ≤ 3*sLow ∧ 5*sLow ≤ 9*(sHigh-sLow) ∧
    early < 27/10 := by
  rw [early,fold_values.1,fold_values.2.1,two_inv_root]
  have ⟨ha,hb⟩ := inv_root
  constructor
  · linarith
  constructor <;> linarith

theorem root_gap (h : Outer m p) (hs : s ∈ band) : p s - m s ≤ 11/10 := by
  obtain ⟨hm,hl,hp,hr⟩ := h.2.2 _ hs
  have hz : p s - m s ≠ 0 := by linarith [outer_signs.1,outer_signs.2]
  let a := p s + 3/50
  let b := m s + 3/50
  have he : (p s - m s)*(3-10*(a^2+a*b+b^2)) = 0 := by
    rw [← sub_eq_zero.mpr (hp.trans hm.symm)]
    unfold R a b
    ring
  have hq := (mul_eq_zero.mp he).resolve_left hz
  unfold a b at hq
  nlinarith [sq_nonneg (p s+m s+2*(3/50)),sq_nonneg (p s-m s-11/10)]

theorem reciprocal_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : a+b ≤ 77/10) :
    31/60 ≤ 1/b + 1/a := by
  field_simp
  nlinarith only [sq_nonneg (a-b), mul_le_mul_of_nonneg_right hg (add_pos ha hb).le,
    ha,hb]

theorem speed_lo (hw : Speed w) (hs : s ∈ band) : 31/60 ≤ w s := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨hl,hr⟩ := h.signs hs
  have hgap : F (p s) + -F (m s) ≤ 77/10 := by
    unfold F
    linarith only [root_gap h hs]
  rw [speedSum,abs_of_neg hl]
  exact reciprocal_sum hr (neg_pos.mpr hl) hgap

theorem speed_ends (hw : Speed w) : w sLow ≤ 4/5 ∧ w sHigh ≤ 4/5 := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨a,b,hh,ha,hb⟩ := scalar_outer
  have hm : m sLow = eL :=
    R_left.injOn (h.2.2 _ low_band).2.1 le_rfl (h.2.2 _ low_band).1
  have hp : p sHigh = eR :=
    R_right.injOn (h.2.2 _ high_band).2.2.2 le_rfl (h.2.2 _ high_band).2.2.1
  have hl : m sHigh = -(3/50) - 2/√10 := ((h.unique hh).1 high_band).trans ha
  have hr : p sLow = -(3/50) + 2/√10 := ((h.unique hh).2 low_band).trans hb
  have hm₀ : 13/5 ≤ -F (m sLow) := by
    rw [hm,F,eL]
    linarith [inv_root.1]
  have hp₀ : 39/10 ≤ F (p sLow) := by
    rw [hr,F,two_inv_root]
    linarith [inv_root.1]
  have hm₁ : 24/5 ≤ -F (m sHigh) := by
    rw [hl,F,two_inv_root]
    linarith [inv_root.1]
  have hp₁ : 17/10 ≤ F (p sHigh) := by
    rw [hp,F,eR]
    linarith [inv_root.1]
  constructor
  · rw [speedSum,abs_of_neg (h.signs low_band).1]
    apply le_trans (add_le_add (one_div_le_one_div_of_le (by norm_num) hm₀)
      (one_div_le_one_div_of_le (by norm_num) hp₀))
    norm_num
  rw [speedSum,abs_of_neg (h.signs high_band).1]
  apply le_trans (add_le_add (one_div_le_one_div_of_le (by norm_num) hm₁)
    (one_div_le_one_div_of_le (by norm_num) hp₁))
  norm_num

theorem speed_margin (hw : Speed w) (hs : s ∈ band) :
    14/5 * (w sLow-w s) < w sLow ∧ 14/5 * (w sHigh-w s) < w sHigh := by
  obtain ⟨hl,hr⟩ := speed_ends hw
  constructor <;> linarith only [hl,hr,speed_lo hw hs]

end Stationary
end PeriodicFronts
