module
public import Solutions.PastSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local temporal control for the two normalized observations
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {V₀ : Vector} {E A : ℝ → ℝ}

theorem cubic_bound (ha : |x| ≤ M) (hb : |y| ≤ M) :
    |cubicSlope x y| ≤ 3+30*(M+1)^2 := by
  have h₁ : |x+3/50| ≤ M+1 := (abs_add_le _ _).trans (by norm_num; linarith)
  have h₂ : |y+3/50| ≤ M+1 := (abs_add_le _ _).trans (by norm_num; linarith)
  have hu := (abs_nonneg _).trans h₁
  have hh := (abs_sub (3:ℝ) (10*((x+3/50)^2+(x+3/50)*(y+3/50)+(y+3/50)^2)))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10),abs_of_pos (by norm_num : (0:ℝ)<3)] at hh
  refine hh.trans ?_
  have he := (abs_add_le ((x+3/50)^2+(x+3/50)*(y+3/50)) ((y+3/50)^2)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_pow,abs_pow] at he
  linarith only [he,pow_le_pow_left₀ (abs_nonneg _) h₁ 2,
    pow_le_pow_left₀ (abs_nonneg _) h₂ 2,mul_le_mul h₁ h₂ (abs_nonneg _) hu]

def eCost (η M C : ℝ) := |beta/η| * ((3+30*(M+1)^2)*C+C)
def gCost (ε M C : ℝ) := |ε| * C + 7*M*C + 28*C

theorem Vector.Size.rateE (h : V₀.Size C t) (he : |E t| ≤ M) (ha : |A t| ≤ M) (η : ℝ) :
    |V₀.rateE η E A t| ≤ eCost η M C := by
  rw [Vector.rateE,abs_mul,eCost]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ (h.mass 0)))
    (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul (cubic_bound he ha) h.field (abs_nonneg _) (by positivity)

theorem Vector.Size.rateG (h : V₀.Size C t) (he : |E t| ≤ M)
    (hn : n t x ∈ Icc (0:ℝ) 1) (hm : m₀ t x ∈ Icc (0:ℝ) 1) (ε : ℝ) :
    |V₀.rateG ε E n m₀ t x| ≤ gCost ε M C := by
  have hM := (abs_nonneg _).trans he
  have hi : |1-n t x-m₀ t x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hn.2,hm.2],by linarith only [hn.1,hm.1]⟩
  rw [Vector.rateG,gCost]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.second x) (abs_nonneg _)
  · rw [abs_mul,abs_mul,F,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hi).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))) (h.first x) (abs_nonneg _) (by positivity)
  · have hj : |m₀ t x*(1-m₀ t x)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]
      exact (mul_le_of_le_one_right hm.1 (sub_le_self _ hm.1)).trans hm.2
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<28)]
    exact (mul_le_of_le_one_right (by positivity) hj).trans
      (mul_le_mul_of_nonneg_left h.field (by norm_num))

end PastFlow

end Attract

end PeriodicFronts
