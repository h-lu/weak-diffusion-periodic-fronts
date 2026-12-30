module
public import Solutions.PassGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform comparison of different readouts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

def radiusC (k : ℝ) := (1+8*(1/k))/k
def crossingC (k : ℝ) := (radiusC k+2*(1/k))/k
def inverseC (k K : ℝ) := (3*K/k^2*crossingC k + 2*(1/k)/k + radiusC k)/k^2
def viewC (k K : ℝ) := radiusC k + 2*crossingC k + inverseC k K

theorem radiusC_pos (hk : 0 < k) : 0 < radiusC k := by unfold radiusC; positivity

theorem crossingC_pos (hk : 0 < k) : 0 < crossingC k := by
  have := radiusC_pos hk
  unfold crossingC
  positivity

theorem inverseC_pos (hk : 0 < k) (hK : 0 < K) : 0 < inverseC k K := by
  have := radiusC_pos hk
  have := crossingC_pos hk
  unfold inverseC
  positivity

theorem viewC_pos (hk : 0 < k) (hK : 0 < K) : 0 < viewC k K := by
  have := radiusC_pos hk
  have := crossingC_pos hk
  have := inverseC_pos hk hK
  unfold viewC
  positivity

namespace View
variable (a : View d k K g s r z) (b' : View d k K f t u w)
include a

theorem weaken (hp : 0 < m) (hl : m ≤ k) (hu : K ≤ L) : View d m L g s r z :=
  ⟨⟨hp,⟨a.data.radius.1,a.data.radius.2.trans hu⟩,a.data.level,hl.trans a.data.cut,
    fun _ hx => ⟨hl.trans (a.data.slope _ hx).1,(a.data.slope _ hx).2.trans hu⟩,
    a.data.tail,a.data.crossing,a.data.observation⟩,a.reg,fun _ hx => (a.grad _ hx).trans hu⟩

include b'

theorem compare (hm : levelSize weight (fun x => g x-f x) ≤ M) :
    |r-u| + |B z-B w| + |1/(g z+r)-1/(f w+u)| ≤ viewC k K*(|s-t|+M) := by
  let D := |s-t|+M
  have hk := a.data.pos
  have hK := a.data.M_pos
  have hM := (Mix.size_nonneg (a.slice b').finite).trans hm
  have h₁ : |s-t| ≤ D := le_add_of_nonneg_right hM
  have h₂ : M ≤ D := le_add_of_nonneg_left (abs_nonneg _)
  have hr : |r-u| ≤ radiusC k*D := by
    rw [radiusC,div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm]
    apply (a.radii b' hm).trans
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1/k by positivity)]
  have hz : |z-w| ≤ crossingC k*D := by
    rw [crossingC,div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm]
    apply (a.crossings b' hm).trans
    linarith only [hr,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1/k by positivity)]
  have hb := (B_gap a.data.level b'.data.level).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
  have hp : |1/(g z+r)-1/(f w+u)| ≤ inverseC k K*D := by
    apply (a.inverse b' hm).trans
    rw [inverseC,div_mul_eq_mul_div _ _ D]
    apply div_le_div_of_nonneg_right _ (sq_nonneg k)
    rw [add_mul,add_mul,mul_assoc (3*K/k^2)]
    apply add_le_add _ hr
    apply add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) _
    rw [div_mul_eq_mul_div _ _ D]
    apply div_le_div_of_nonneg_right _ hk.le
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1/k by positivity)]
  change _ ≤ viewC k K*D
  rw [viewC,add_mul,add_mul,mul_assoc 2]
  exact add_le_add (add_le_add hr hb) hp

end View

end Passage

end PeriodicFronts
