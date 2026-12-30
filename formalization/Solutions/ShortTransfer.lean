module
public import Solutions.ShortJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Converting the sharpened exterior energy to a bound for the pressure displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem peak_total (h : Recur.Peak d w G)
    (hne : project d (G 0) w ≠ center d (G 0) w) :
    let f := G 0
    ratio d (f.z sLow)*total d f w ^ 2 ≤ allowance d f*(TrialFlow.trial d f w).No^2 := by
  have hn := h.near
  have hf := h.occurs.1 0
  have hw := h.speed
  have hr := occurs_regular h.occurs hn.low hw 0
  have hc := fun (y : ℝ) (hy : y ∈ Ico ((G 0).z sLow) 1) =>
    JointMass.uniform_bound hn hw h.occurs 0 hy
  have ha := fun (y : ℝ) (hy : y ∈ Ico ((G 0).z sLow) 1) =>
    average_limit hn hw h.occurs 0 hy
  have hi := pull_bound hn hf hc hw hr ha
  have ht : 0 ≤ total d (G 0) w :=
    add_nonneg (cost_nonneg hn hf hw) (mul_nonneg hn.1.le (abs_nonneg _))
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (total_pull hn hf hw hr hc hne) 2)
    (ratio_pos hn (hf.level low_band)).le
  dsimp only
  linarith only [he,hi]

theorem total_floor (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    gap d * |project d f w-center d f w| ≤ total d f w := by
  have hu := radius_pos hn hf hw
  have hi := mismatch_nonneg hn hf hw
  have ha := scaled_pos hn
  have hg := hn.1
  unfold total cost increment
  rw [add_mul]
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem transfer (h : Recur.Peak d w G) (hk : 0 ≤ k)
    (he : allowance d (G 0) ≤ ratio d ((G 0).z sLow)*(k*gap d)^2) :
    |project d (G 0) w-center d (G 0) w| ≤ k*(TrialFlow.trial d (G 0) w).No := by
  have hf := h.occurs.1 0
  have ho := CutCost.No_nonneg d (G 0) w
  by_cases hn : project d (G 0) w = center d (G 0) w
  · rw [hn,sub_self,abs_zero]
    exact mul_nonneg hk ho
  have hg := h.near.1
  have hi := ratio_pos h.near (hf.level low_band)
  apply le_of_mul_le_mul_left _ hg
  refine (total_floor h.near hf h.speed).trans (le_of_sq_le_sq ?_
    (mul_nonneg hg.le (mul_nonneg hk ho)))
  apply le_of_mul_le_mul_left _ hi
  refine (peak_total h hn).trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_)
  ring

end ShortCrossing

end PeriodicFronts
