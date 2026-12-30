module
public import Solutions.PassFrame
public import Solutions.CubicFold
public import Solutions.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common orientation for the two physical directions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u p q ε η ρ i : ℝ} {f g : ℝ → ℝ} {W V : Window} {P Q : Leg d}

def unit : ℝ := 1/√10
def edge : ℝ := 3*unit/2
def mark : ℝ := -(5*unit/4)
def fold : ℝ := -unit
def bridge : ℝ := -(1/4)
def G (x : ℝ) : ℝ := 10*x^3-3*x
def D (x : ℝ) : ℝ := 30*x^2-3

theorem unit_range : 79/250 < unit ∧ unit < 317/1000 := Stationary.inv_root
theorem unit_sq : unit^2 = 1/10 := Cubic.unit_square

theorem edge_mark : -edge < mark := by
  unfold edge mark
  linarith only [unit_range.1]

theorem mark_fold : mark < fold := by unfold mark fold; linarith only [unit_range.1]
theorem fold_bridge : fold < bridge := by unfold fold bridge; linarith only [unit_range.1]
theorem bridge_edge : bridge < edge := by unfold edge bridge; linarith only [unit_range.1]
theorem mark_bridge : mark < bridge := mark_fold.trans fold_bridge
theorem mark_edge : mark < edge := mark_bridge.trans bridge_edge

theorem G_deriv (x : ℝ) : HasDerivAt G (D x) x := by
  refine ((((hasDerivAt_id' x).fun_pow 3).const_mul 10).fun_sub
    ((hasDerivAt_id' x).const_mul 3)).congr_deriv ?_
  norm_num [D]
  <;> ring

theorem G_edge : G (-edge) = 9/8*unit := by
  unfold G edge
  linear_combination -135/4*unit*unit_sq

theorem G_mark : G mark = 115/64*unit := by
  unfold G mark
  linear_combination -625/32*unit*unit_sq

theorem G_fold : G fold = 2*unit := by
  unfold G fold
  linear_combination -10*unit*unit_sq

structure Arc where
  x : ℝ → ℝ
  z : ℝ → ℝ
  start : ℝ
  stop : ℝ

def Arc.h (U : Arc) (t : ℝ) := U.z t - G (U.x t)
def Arc.v (U : Arc) := deriv U.z

structure Crossing (U : Arc) : Prop where
  order : U.start < U.stop
  beginX : U.x U.start = -edge
  beginZ : U.z U.start ∈ Icc (-1) (-(1/2))
  endX : U.x U.stop = edge
  first : ∀ t ∈ Ioo U.start U.stop, U.x t < edge

structure Run (m η : ℝ) (U : Arc) : Prop extends Crossing U where
  pos : 0 < m
  small : m ≤ 1
  relax : 0 < η
  dx : ∀ t, HasDerivAt U.x (U.h t / (5*η)) t
  dz : ∀ t, HasDerivAt U.z (U.v t) t
  boundedX : ∀ t, |U.x t| ≤ 3
  boundedZ : ∀ t, |U.z t| ≤ 20
  boundedV : ∀ t, |U.v t| ≤ 20
  ascend : ∀ t, U.x t ≤ bridge → m ≤ U.v t

def arc (i : ℝ) (P : Leg d) : Arc :=
  ⟨fun t => -i*(electric P.Y t+3/50),fun t => i*(sensor P.Y t-29/10),P.start,P.stop⟩

def Side (i : ℝ) := i = -1 ∨ i = 1

theorem Side.abs_eq (hi : Side i) : |i| = 1 := by rcases hi with rfl|rfl <;> norm_num
theorem Side.neg_abs (hi : Side i) : |-i| = 1 := by rw [abs_neg,hi.abs_eq]

theorem side_of_on (hp : P.On W ε η i) : Side i := hp.2.2.imp And.left And.left

theorem x_equal (hi : Side i) :
    (arc i P).x t = (arc i Q).x s ↔ electric P.Y t = electric Q.Y s := by
  rcases hi with rfl|rfl <;> simp [arc]

theorem z_gap (hi : Side i) :
    |(arc i P).z t - (arc i Q).z s| = |sensor P.Y t - sensor Q.Y s| := by
  show |i*(sensor P.Y t-29/10)-i*(sensor Q.Y s-29/10)| = _
  rw [← mul_sub,abs_mul,hi.abs_eq,one_mul,sub_sub_sub_cancel_right]

theorem x_mark (hi : Side i) : (arc i P).x t = mark ↔
    electric P.Y t = (if i = -1 then (jMinus+eL)/2 else (jPlus+eR)/2) := by
  have he : (3:ℝ)/(2*√10) = 3*unit/2 := by unfold unit; ring
  rcases hi with rfl|rfl <;> norm_num [arc,mark,jMinus,jPlus,eL,eR,he,← show unit = 1/√10 from rfl] <;>
    constructor <;> intro h <;> linarith only [h]

end Passage

end PeriodicFronts
