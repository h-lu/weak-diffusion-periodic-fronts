module
public import Solutions.PassExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorbed landing estimates at the prescribed phases
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

/-- Early estimates with constants chosen before the two legs. -/
structure Land (m C M η : ℝ) (U T : Arc) (a b c e j o : ℝ) (f : ℝ → ℝ) : Prop
    extends Comparison m C M η U T a b c e j o f where
  tiny : η ≤ m/100000
  small_exit : exitC m C*η ≤ 1/2

theorem land_ev (hm : 0 < m) (C : ℝ) :
    Small fun _ η => η ≤ m/100000 ∧ exitC m C*η ≤ 1/2 := by
  have ht := relax_zero.const_mul (exitC m C)
  rw [mul_zero] at ht
  refine small_iff.mpr ?_
  filter_upwards [relax_zero.eventually_lt_const (show 0 < m/100000 by positivity),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with p he hu
  exact ⟨he.le,hu.le⟩

namespace Land
variable (p' : Land m C M η U T a b c e j o f)
include p'

theorem at_exit : |gapZ U T f a| ≤ 2*exitC m C*η*budget U T M := by
  rw [gapZ,p'.join]
  exact p'.exit_bound p'.tiny p'.small_exit

theorem at_start : gapZ U T f U.start = T.z T.start-U.z U.start := by rw [gapZ,p'.start]

theorem z_le (ht : t ∈ Icc U.start a) : |gapZ U T f t|+M ≤ 2*budget U T M :=
  (p'.early ht).trans (p'.absorb p'.tiny p'.small_exit)

theorem x_le (ht : t ∈ Icc U.start a) : |gapX U T f t| ≤ 2*sizeX m C*budget U T M := by
  apply (p'.x_early p'.tiny ht).trans
  linarith only [mul_le_mul_of_nonneg_left (p'.absorb p'.tiny p'.small_exit)
    (sizeX_pos p'.fst.pos p'.const_pos).le]

theorem rate (ht : t ∈ Ioo U.start a) :
    |1-deriv f t| ≤ 2*sizeRate m C*budget U T M := by
  rw [abs_sub_comm]
  apply (p'.rate_early p'.tiny ht).trans
  linarith only [mul_le_mul_of_nonneg_left (p'.absorb p'.tiny p'.small_exit)
    (sizeRate_pos p'.fst.pos p'.const_pos).le]

theorem driver_same (ht : t ∈ Icc a U.stop) :
    |T.v (f t)-U.v t| ≤ C*(|gapZ U T f t|+M) := by
  obtain ⟨L,_,he⟩ := p'.driver _ (Icc_subset_Icc_left p'.fst.time.1.le ht)
  rw [p'.field _ ht,sub_self,mul_zero,add_zero] at he
  exact he

end Land

end Passage

end PeriodicFronts
