module
public import Solutions.PassRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two endpoint errors and the provisional landing bound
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

def entry (U T : Arc) := |T.z T.start-U.z U.start|
def exitErr (U T : Arc) (a e : ℝ) := |T.z e-U.z a|
def budget (U T : Arc) (M : ℝ) := entry U T+M
def total (U T : Arc) (a e M : ℝ) := entry U T+exitErr U T a e+M

theorem entry_nn (U T : Arc) : 0 ≤ entry U T := abs_nonneg _
theorem exit_nn (U T : Arc) (a e : ℝ) : 0 ≤ exitErr U T a e := abs_nonneg _

structure Comparison (m C M η : ℝ) (U T : Arc) (a b c e j o : ℝ) (f : ℝ → ℝ) : Prop
    extends Pair m η U T a b c e j o f where
  const_pos : 0 < C
  error_nn : 0 ≤ M
  driver : ∀ t ∈ Icc U.start U.stop, Drivers m C M U T t (f t)

namespace Comparison
variable (p' : Comparison m C M η U T a b c e j o f)
include p'

theorem budget_nn : 0 ≤ budget U T M := add_nonneg (entry_nn U T) p'.error_nn
theorem total_nn : 0 ≤ total U T a e M :=
  add_nonneg (add_nonneg (entry_nn U T) (exit_nn U T a e)) p'.error_nn

theorem err_le : M ≤ budget U T M := le_add_of_nonneg_left (entry_nn _ _)

theorem exit_le : exitErr U T a e ≤ total U T a e M :=
  (le_add_of_nonneg_left (entry_nn U T)).trans (le_add_of_nonneg_right p'.error_nn)

theorem endpoints : |T.rise e-U.rise a| ≤ entry U T+exitErr U T a e := by
  rw [Arc.rise,Arc.rise,show T.z e-T.z T.start-(U.z a-U.z U.start) =
    (U.z U.start-T.z T.start)+(T.z e-U.z a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm (U.z U.start)]
  exact le_rfl

theorem z_affine (ht : t ∈ Icc U.start a) : gapZ U T f t =
    (1-U.phase a t)*(T.z T.start-U.z U.start)+U.phase a t*(T.z e-U.z a) := by
  rw [gapZ,p'.snd.affine (f t),p'.phase _ ht,p'.fst.affine t]
  ring

theorem z_early (ht : t ∈ Icc U.start a) : |gapZ U T f t| ≤ entry U T+exitErr U T a e := by
  have hh := p'.fst.phase_range ht
  rw [p'.z_affine ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2),abs_of_nonneg hh.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1))
    (mul_le_of_le_one_left (abs_nonneg _) hh.2)

theorem early (ht : t ∈ Icc U.start a) : |gapZ U T f t|+M ≤ total U T a e M :=
  add_le_add (p'.z_early ht) le_rfl

theorem z_tilt (ht : t ∈ Icc U.start a) (hi : |i| = 1)
    (he : i*(T.z e-U.z a) = exitErr U T a e) :
    exitErr U T a e-2*(1-U.phase a t)*total U T a e M ≤ i*gapZ U T f t := by
  have hh := p'.fst.phase_range ht
  have hu : |i*(T.z T.start-U.z U.start)| = entry U T := by rw [abs_mul,hi,one_mul]; rfl
  have hl : -(2*total U T a e M) ≤ i*(T.z T.start-U.z U.start)-exitErr U T a e := by
    unfold total
    linarith only [hu,neg_le_abs (i*(T.z T.start-U.z U.start)),
      p'.error_nn,entry_nn U T,exit_nn U T a e]
  rw [p'.z_affine ht]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hh.2),
    congrArg (fun x => U.phase a t*x) he]

end Comparison

end Passage

end PeriodicFronts
