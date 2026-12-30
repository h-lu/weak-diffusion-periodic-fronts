module
public import Solutions.MassDistanceTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The sign of the error in the weighted primitives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def slack (f : Shape) (w : ℝ → ℝ) (p a b c k x : ℝ) :=
  p*mass f w p x - tail a b c k x

theorem slack_zero (f : Shape) (w : ℝ → ℝ) (p a b c k : ℝ) :
    slack f w p a b c k 0 = 0 := by simp [slack,mass,tail_zero]

theorem shell_density (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    2*x*density f w p (1-x) = 2/(2-x)-p*shell f w p x := by
  have ht : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,hx.2.trans (by norm_num)⟩
  have hu := sub_pos.mpr ht.2
  have hv := hx.1
  rw [density,strip_B,shell_eq _ _ _ ht]
  field_simp

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem slack_cont (hp : 0 < p) (a b c k : ℝ) :
    ContinuousOn (slack f w p a b c k) (Icc 0 1) :=
  ((continuousOn_const.mul (mass_cont hf hw hp)).sub
    (tail_cont a b c k)).mono (fun _ hx => short_strip hx)

theorem slack_rate (hp : 0 < p) (a b c k : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slack f w p a b c k)
      (2*x*(polynomial a b c k (1-x) - density f w p (1-x))) x := by
  have ht : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,hx.2.trans (by norm_num)⟩
  refine (((mass_deriv hf hw hp ht).const_mul p).sub
    (tail_rate (Ioo_subset_Ico_self ht) a b c k)).congr_deriv ?_
  linarith only [shell_density f w p hx]

theorem slack_lower (hp : 0 < p)
    (h : ∀ t ∈ levels, density f w p t ≤ polynomial a b c k t) :
    MonotoneOn (slack f w p a b c k) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (slack_cont hf hw hp _ _ _ _)
  · rw [interior_Icc]
    exact fun _ hx => (slack_rate hf hw hp a b c k hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(slack_rate hf hw hp a b c k hx).deriv]
  exact mul_nonneg (mul_nonneg two_pos.le hx.1.le)
    (sub_nonneg.mpr (h _ (short_level (Ioo_subset_Ioc_self hx))))

theorem slack_upper (hp : 0 < p)
    (h : ∀ t ∈ levels, polynomial a b c k t ≤ density f w p t) :
    AntitoneOn (slack f w p a b c k) (Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (slack_cont hf hw hp _ _ _ _)
  · rw [interior_Icc]
    exact fun _ hx => (slack_rate hf hw hp a b c k hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(slack_rate hf hw hp a b c k hx).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le hx.1.le)
    (sub_nonpos.mpr (h _ (short_level (Ioo_subset_Ioc_self hx))))

end MassDistance

end PeriodicFronts
