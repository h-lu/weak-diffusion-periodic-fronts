module
public import Solutions.EndTiny
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Excluding positive entropy maxima at a large crossing distance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def cutoff : ℝ := (1000000:ℝ)^8

theorem cutoff_large : 100 ≤ cutoff := by rw [cutoff]; norm_num

theorem root_scale (hx : cutoff ≤ X) : ∃ T : ℝ, 1000000 ≤ T ∧ X = T^8 := by
  have hx0 : 0 ≤ X := by linarith only [cutoff_large,hx]
  have he : X = (√(√(√X)))^8 := by
    rw [show (√(√(√X)))^8 = (((√(√(√X)))^2)^2)^2 by ring,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt hx0]
  refine ⟨_,?_,he⟩
  by_contra! hh
  exact (pow_lt_pow_left₀ hh (sqrt_nonneg _) (by decide : 8 ≠ 0)).not_ge (hx.trans_eq he)

theorem strict_estimate (hn : Near d) (hi : 0 < x)
    (ha : |a| ≤ 1/8*x^2) (hb : |b| ≤ 1/8*x^2)
    (hc : |c| ≤ 1/4*x*y) (hl : |l| ≤ 1/8*x*y) :
    2*(a+b+c+l) < x^2 + EdgeGain.budget d*y^2 := by
  linarith only [(le_abs_self _).trans ha,(le_abs_self _).trans hb,(le_abs_self _).trans hc,
    (le_abs_self _).trans hl,mul_le_mul_of_nonneg_right (EdgeGain.budget_range hn).1.le
      (sq_nonneg y),sq_nonneg (x-y),sq_pos_of_pos hi,sq_nonneg y]

theorem exclude_distant (hp : Recur.Peak d w G) (h : Distant d (G 0) w T)
    (ht : 1000000 ≤ T) : False := by
  have hm := fourth hp.near hp.speed h.small hp.occurs 0
  have he := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.tail ht) (TraceCost.Ni_nonneg d (G 0) w))
      (CutCost.No_nonneg d (G 0) w))
  exact (strict_estimate hp.near (TraceCost.interior_pos hp)
    (h.first_tiny ht) h.second (h.third_tiny ht) he).not_ge (EdgeGain.threshold hp)

theorem peak_distance (hp : Recur.Peak d w G) (hg : gap d ≤ 1/2) :
    distance ((G 0).z sLow) < cutoff := by
  by_contra! hx
  obtain ⟨T,ht,he⟩ := root_scale hx
  exact exclude_distant hp
    ⟨peak_regime hp hg (cutoff_large.trans hx),by linarith only [ht],he⟩ ht

end EndGap

end PeriodicFronts
