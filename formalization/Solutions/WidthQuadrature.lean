module
public import Solutions.WidthEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding a capped cost on either side of a cut
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem interval_upper {F : ℝ → ℝ} (ha : 0 < a) (hxy : x ≤ y)
    (hx : 0 < u + v*x) (hy : 0 < u + v*y)
    (hi : IntervalIntegrable F volume x y)
    (hh : ∀ t ∈ Icc x y, F t ≤ (a/(u+v*t))^2) :
    (∫ t in x..y, F t) ≤ a^2 * ((y-x) / ((u+v*x)*(u+v*y))) := by
  have hk := pow_pos ha 2
  have he := ShellBound.integral_upper hxy hx hy (hi.div_const (a^2)) (fun t ht => by
    change F t/a^2*(u+v*t)^2 ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hk,one_mul]
    have hs := hh t ht
    rw [div_pow,le_div_iff₀ (pow_pos (secant_pos hx hy ht) 2)] at hs
    exact hs)
  rw [intervalIntegral.integral_div,div_le_iff₀ hk,mul_comm _ (a^2)] at he
  exact he

theorem near_zero (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) (m : ℝ) :
    total a b m r ≤ a^2 * r / (1+b*r) := by
  have he := interval_upper ha hr (u := 1) (v := b) (by simp) (by positivity)
    (cost_interval ha.le hb hr m) (fun _ _ => min_le_left _ _)
  simpa only [mul_zero,add_zero,one_mul,sub_zero,mul_div_assoc,total] using he

theorem split_cost (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m) (ht : 0 < t) (htr : t ≤ r) :
    total a b m r ≤ a^2*t/(1+b*t)+m^2*((r-t)/(t*r)) := by
  have hr := ht.trans_le htr
  have hi := cost_interval ha.le hb ht.le m
  have hj := hi.symm.trans (cost_interval ha.le hb hr.le m)
  have he := interval_upper hm htr (u := 0) (v := 1) (by simpa only [one_mul,zero_add] using ht)
    (by simpa only [one_mul,zero_add] using hr) hj (fun x _ => by
      rw [one_mul,zero_add]
      exact min_le_right _ _)
  simp only [one_mul,zero_add] at he
  rw [total,← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact add_le_add (near_zero ha hb ht.le m) he

end WidthBound

end PeriodicFronts
