module
public import Solutions.PastVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform spatial modulus for the second derivative of the primitive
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

theorem l2_interval (hg : Bound₂ g C) (h : x ≤ y) :
    |∫ z in x..y, g z| ≤ C * √(y-x) := by
  let f := (Ioc x y).indicator (fun _ => (1:ℝ))
  have hi : MemLp f 2 volume := memLp_indicator_const (μ := volume) 2
    measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
  have h₂ : size₂ f ^ 2 = y-x := by
    have he : (fun z => f z ^ 2) = f := by
      ext z
      by_cases hz : z ∈ Ioc x y <;> simp [f,hz]
    rw [size₂_sq hi,he]
    unfold f
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one]
  have hh : (fun z => g z*f z) = (Ioc x y).indicator g := by
    ext z
    by_cases hz : z ∈ Ioc x y <;> simp [f,hz]
  have hj := l2_pair hg.1 hi
  rw [hh,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le h] at hj
  conv_rhs => rw [← h₂,sqrt_sq (size₂_nn _)]
  exact hj.trans (mul_le_mul_of_nonneg_right hg.2 (size₂_nn _))

theorem holder_l2 (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g)
    (hg : Bound₂ g C) (x y : ℝ) : |f x - f y| ≤ C * √|x-y| := by
  have hh (a b : ℝ) (h : a ≤ b) : |f b - f a| ≤ C * √|b-a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h),
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        (hc.intervalIntegrable a b)]
    exact l2_interval hg h
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact hh _ _ h
  exact hh _ _ h

theorem jet_holder (h : JetBounds f C) (x y : ℝ) :
    |deriv f x - deriv f y| ≤ C * √|x-y| := by
  have h₁ : ContDiff ℝ 1 (deriv f) := h.smooth.deriv'
  exact holder_l2 (fun z => (h₁.differentiable (by norm_num) z).hasDerivAt)
    (h₁.continuous_deriv (by norm_num)) h.two _ _

end PastFlow

end Attract

end PeriodicFronts
