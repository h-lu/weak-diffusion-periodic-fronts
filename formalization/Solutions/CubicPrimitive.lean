module
public import Solutions.CubicSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact integral of the physical reciprocal speeds through the folds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

/-- The polynomial and logarithmic terms are evaluated in the original field coordinate. -/
def J (x : ℝ) : ℝ := (723/250 * log x - (18/5*x + 15*x^2))/7

theorem J_deriv (hx : x ≠ 0) : HasDerivAt J (-dropR x / F x) x := by
  have hd := hasDerivAt_id' x
  apply ((((hd.log hx).const_mul (723/250)).fun_sub
    ((hd.const_mul (18/5)).fun_add ((hd.fun_pow 2).const_mul 15))).div_const 7).congr_deriv
  unfold dropR F
  field_simp
  <;> ring

theorem J_along {u : ℝ → ℝ} (hc : ContinuousOn u band)
    (he : ∀ s ∈ band, R (u s) = s) (hs : s ∈ Ioo sLow sHigh)
    (hx : u s < eL ∨ eR < u s) :
    HasDerivAt (fun z => J (u z)) (1/F (u s)) s := by
  have hb : band ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hd : HasDerivAt R (-dropR (u s)) (u s) :=
    (R_deriv _).congr_deriv (by unfold dropR; ring)
  have hp := drop_pos hx
  have hi := HasDerivAt.of_local_left_inverse (hc.continuousAt hb) hd
    (neg_ne_zero.mpr hp.ne') (Eventually.mono hb he)
  have hn : u s ≠ 0 := by
    rcases hx with h|h <;> linarith [outer_signs.1,outer_signs.2]
  have hf : F (u s) ≠ 0 := mul_ne_zero (by norm_num) hn
  apply ((J_deriv hn).comp s hi).congr_deriv
  field_simp
  <;> ring

def primitive (m p : ℝ → ℝ) (t : ℝ) := J (p (level t)) - J (m (level t))

theorem primitive_deriv (h : Outer m p) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive m p) (width * W (speedSum m p) t) t := by
  have hs := level_in ht
  obtain ⟨hl,hr⟩ := outer_strict h hs
  have hm := J_along h.1 (fun s hs => (h.2.2 _ hs).1) hs (.inl hl)
  have hp := J_along h.2.1 (fun s hs => (h.2.2 _ hs).2.2.1) hs (.inr hr)
  apply (((hp.fun_sub hm).comp t (level_deriv t))).congr_deriv
  rw [W,speedSum,abs_of_neg (h.signs (Ioo_subset_Icc_self hs)).1,div_neg]
  ring

theorem primitive_cont (h : Outer m p) : ContinuousOn (primitive m p) (Icc 0 1) := by
  have hc : ContinuousOn level (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t => (level_deriv t).continuousAt).continuousOn
  have hm : ∀ s ∈ band, m s ≠ 0 := fun s hs =>
    ((h.2.2 s hs).2.1.trans_lt outer_signs.1).ne
  have hp : ∀ s ∈ band, p s ≠ 0 := fun s hs =>
    (outer_signs.2.trans_le (h.2.2 s hs).2.2.2).ne'
  have hj : ∀ u : ℝ → ℝ, ContinuousOn u band → (∀ s ∈ band, u s ≠ 0) →
      ContinuousOn (fun t => J (u (level t))) (Icc 0 1) := by
    intro u hu hn t ht
    exact ((J_deriv (hn _ (level_mem ht))).continuousAt.comp_continuousWithinAt_of_eq
      ((hu.comp hc (fun _ h => level_mem h)) t ht) rfl)
  exact (hj p h.2.1 hp).sub (hj m h.1 hm)

theorem integral_W (h : Outer m p) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    width * (∫ t in a..b, W (speedSum m p) t) =
      primitive m p b - primitive m p a := by
  have hi := Icc_subset_Icc ha hb
  have hw : Speed (speedSum m p) :=
    ⟨⟨m,p,h,rfl⟩,h.continuous_speed,fun _ hs => h.positive_speed hs,h.speed_deriv⟩
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ((primitive_cont h).mono hi)
    (fun _ ht => primitive_deriv h (Ioo_subset_Ioo ha hb ht))
    ((continuousOn_const.mul ((W_cont hw).mono hi)).intervalIntegrable_of_Icc hab)

end Cubic
end PeriodicFronts
