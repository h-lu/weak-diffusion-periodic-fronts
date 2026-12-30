module
public import Solutions.EdgeScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absolute deviations integrated from either endpoint of a segment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open Stationary Green TrialFlow TraceCost AnchorError
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

theorem parts (hab : a ≤ b) (hc : ContinuousOn F (Icc a b)) :
    (∫ x in a..b, (b-x)*F x) = (∫ x in a..b, ∫ y in a..x, F y) ∧
    (∫ x in a..b, (x-a)*F x) =
      (∫ x in a..b, ((∫ y in a..b, F y) - ∫ y in a..x, F y)) := by
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hp := (intervalIntegral.continuousOn_primitive_interval' hi
    left_mem_uIcc).intervalIntegrable (μ := volume)
  have hj : IntervalIntegrable (fun x => (1-x)*F x) volume a b :=
    ((continuousOn_const.sub continuousOn_id).mul hc).intervalIntegrable_of_Icc hab
  have he := CutCost.prefix_parts hab hc
  constructor
  · simp_rw [show ∀ x, (b-x)*F x = (1-x)*F x - (1-b)*F x from fun x => by ring]
    rw [intervalIntegral.integral_sub hj (hi.const_mul _),intervalIntegral.integral_const_mul,
      he,add_sub_cancel_left]
  simp_rw [show ∀ x, (x-a)*F x = (1-a)*F x - (1-x)*F x from fun x => by ring]
  rw [intervalIntegral.integral_sub (hi.const_mul _) hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hp,intervalIntegral.integral_const,
    smul_eq_mul,he]
  ring

theorem between (hu : Smooth U) (ha : 0 ≤ a) (hb : b < 1) (hab : a ≤ b) :
    |U b-U a| ≤ ∫ y in a..b, |deriv U y| := by
  have hs : Icc a b ⊆ levels := fun _ hy => ⟨ha.trans hy.1,hy.2.trans_lt hb⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hu.cont.mono hs)
    (fun _ hx => hu.d (hs (Ioo_subset_Icc_self hx)))
    ((hu.diff.cont.mono hs).intervalIntegrable_of_Icc hab)
  rw [← he]
  exact intervalIntegral.abs_integral_le_integral_abs hab

theorem deviations (hu : Smooth U) (ha : 0 ≤ a) (hb : b < 1) (hab : a ≤ b) :
    (∫ x in a..b, |U x-U a|) ≤ (∫ x in a..b, (b-x)*|deriv U x|) ∧
    (∫ x in a..b, |U x-U b|) ≤ (∫ x in a..b, (x-a)*|deriv U x|) := by
  have hs : Icc a b ⊆ levels := fun _ hy => ⟨ha.trans hy.1,hy.2.trans_lt hb⟩
  have hc := hu.diff.cont.abs.mono hs
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hp := (intervalIntegral.continuousOn_primitive_interval' hi
    left_mem_uIcc).intervalIntegrable (μ := volume)
  have hd (c : ℝ) : IntervalIntegrable (fun x => |U x-U c|) volume a b :=
    (((hu.cont.mono hs).sub continuousOn_const).abs.intervalIntegrable_of_Icc hab)
  rw [(parts hab hc).1,(parts hab hc).2]
  constructor
  · exact intervalIntegral.integral_mono_on hab (hd a) hp
      (fun x hx => between hu ha (hs hx).2 hx.1)
  refine intervalIntegral.integral_mono_on hab (hd b) (intervalIntegrable_const.sub hp)
    (fun x hx => ?_)
  rw [abs_sub_comm]
  have hj := (hc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
    (μ := volume) hx.1
  have hk := (hc.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
    (μ := volume) hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hk, add_sub_cancel_left]
  exact between hu (hs hx).1 hb hx.2

end ObservedMean

end PeriodicFronts
