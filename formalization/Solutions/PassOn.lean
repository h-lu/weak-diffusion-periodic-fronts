module
public import Solutions.PassArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical crossing and the equations in the oriented variables
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

theorem sections (hp : P.On W ε η i) (he : W.error ε η ≤ 1/10) :
    Crossing (arc i P) := by
  have hj : (3:ℝ)/(2*√10) = edge := by unfold edge unit; ring
  have hs : (2:ℝ)/√10 = 2*unit := Stationary.two_inv_root
  rcases hp.2.2 with ⟨rfl,T,ha,_,hx,_,hy,_,_,_,ht,_,hz,_⟩|
    ⟨rfl,T,_,ha,_,_,hx,_,hy,_,_,ht,_,hz,_⟩
  · refine ⟨sub_pos.mp (W.pos.trans_le ha.1),?_,?_,?_,?_⟩
    · simp only [arc,hx,jMinus,hj]
      ring
    · rw [fold_values.2.1,hs,abs_le] at hz
      simp only [arc,mem_Icc,neg_one_mul]
      constructor <;> linarith only [hz.1,hz.2,he,unit_range.1,unit_range.2]
    · simp [arc,hy,jPlus,hj]
    intro t hu
    have hh := ht t hu
    rw [jPlus,hj] at hh
    simp only [arc,neg_neg,one_mul]
    linarith only [hh]
  refine ⟨sub_pos.mp (W.pos.trans_le ha.1),?_,?_,?_,?_⟩
  · simp [arc,hx,jPlus,hj]
  · rw [fold_values.1,hs,abs_le] at hz
    simp only [arc,mem_Icc,one_mul]
    constructor <;> linarith only [hz.1,hz.2,he,unit_range.1,unit_range.2]
  · simp [arc,hy,jMinus,hj]
  intro t hu
  have hh := ht t hu
  rw [jMinus,hj] at hh
  simp only [arc,neg_one_mul]
  linarith only [hh]

namespace Frame
variable (a : Frame k K ε η P) (hi : Side i)
include a

theorem inv_bound (t : ℝ) : 0 ≤ inverseSlope P.Q t (P.z t) ∧
    inverseSlope P.Q t (P.z t) ≤ 1/k := by
  have hh := (a.read t).data
  have hg := hh.lower hh.level
  rw [centered,sub_add_cancel] at hg
  exact ⟨(one_div_pos.mpr (hh.pos.trans_le hg)).le,one_div_le_one_div_of_le hh.pos hg⟩

theorem dz (i t : ℝ) : HasDerivAt (arc i P).z ((arc i P).v t) t :=
  (((a.sensor_deriv t).sub_const (29/10)).const_mul i).differentiableAt.hasDerivAt

theorem dz_eq (i t : ℝ) : (arc i P).v t = i * deriv (sensor P.Y) t :=
  (((a.sensor_deriv t).differentiableAt.hasDerivAt.sub_const (29/10)).const_mul i).deriv

theorem dx_eq (i t : ℝ) : deriv (arc i P).x t = -i * deriv (electric P.Y) t :=
  (((a.electric_deriv t).differentiableAt.hasDerivAt.add_const (3/50)).const_mul (-i)).deriv

include hi

theorem dx (t : ℝ) : HasDerivAt (arc i P).x ((arc i P).h t / (5*η)) t := by
  refine (((a.electric_deriv t).add_const (3/50)).const_mul (-i)).congr_deriv ?_
  rcases hi with rfl|rfl <;> simp only [Arc.h,arc,G,R,beta,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem velocity (t : ℝ) : (arc i P).v t =
    -7*B (P.z t)*((arc i P).x t + 3*i/50) + 2*ε*i*inverseSlope P.Q t (P.z t) := by
  rw [a.dz_eq,(a.sensor_deriv t).deriv,F]
  rcases hi with rfl|rfl <;> simp only [arc] <;> ring

theorem line (t : ℝ) : |(arc i P).x t + 3*i/50| ≤ 2 := by
  have he : (arc i P).x t + 3*i/50 = -i*electric P.Y t := by simp only [arc]; ring
  rw [he,abs_mul,hi.neg_abs,one_mul]
  exact a.electric_bound t

theorem x_bound (t : ℝ) : |(arc i P).x t| ≤ 3 := by
  simp only [arc,abs_mul,hi.neg_abs,one_mul]
  have hl := abs_le.mp (a.electric_bound t)
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2]

theorem z_bound (t : ℝ) : |(arc i P).z t| ≤ 20 := by
  simp only [arc,abs_mul,hi.abs_eq,one_mul]
  have hl := abs_le.mp (a.sensor_bound t)
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2]

end Frame

end Passage

end PeriodicFronts
