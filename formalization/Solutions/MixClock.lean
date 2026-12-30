module
public import Solutions.MixBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential time weight and localization of positive maxima
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {E : Type*} [TopologicalSpace E] {S : Set E} {V : ℝ → E → ℝ}

def clock (γ l t : ℝ) := exp (γ*(t-l))

theorem clock_pos (γ l t : ℝ) : 0 < clock γ l t := exp_pos _

theorem clock_left (γ l : ℝ) : clock γ l l = 1 := by simp [clock]

theorem clock_cont (γ l : ℝ) : Continuous (clock γ l) := by unfold clock; fun_prop

theorem clock_deriv (γ l t : ℝ) :
    HasDerivAt (clock γ l) (clock γ l t*γ) t :=
  (((((hasDerivAt_id' t).sub_const l).const_mul γ).exp)).congr_deriv (by simp [clock])

theorem clock_mono (hγ : 0 ≤ γ) (ht : t ≤ r) (l : ℝ) : clock γ l t ≤ clock γ l r :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht (le_refl l)) hγ)

theorem clock_product (hd : HasDerivAt f p t) (γ l : ℝ) :
    HasDerivAt (fun u => clock γ l u*f u) (clock γ l t*(γ*f t+p)) t :=
  ((clock_deriv γ l t).fun_mul hd).congr_deriv (by ring)

theorem Captured.weigh (hu : Captured l r S V) (hγ : 0 ≤ γ)
    (hf : ∀ u ∈ Icc l r, 0 ≤ f u) :
    Captured l r S (fun t x => clock γ l t * V t x-f t) := by
  intro η hη
  obtain ⟨H,hH,hi,he⟩ := hu _ (div_pos hη (clock_pos γ l r))
  refine ⟨H,hH,hi,?_⟩
  intro t ht x hx hp
  have hh : η ≤ clock γ l t*V t x := hp.trans (sub_le_self _ (hf _ ht))
  have hv : 0 ≤ V t x := nonneg_of_mul_nonneg_right (hη.le.trans hh) (clock_pos γ l _)
  refine he t ht x hx ((div_le_iff₀ (clock_pos γ l r)).mpr ?_)
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right (clock_mono hγ ht.2 l) hv)

theorem strip_weigh (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S))
    (hf : ContinuousOn f (Icc l r)) (γ : ℝ) :
    ContinuousOn (Function.uncurry (fun t x => clock γ l t*V t x-f t)) (Icc l r ×ˢ S) :=
  (((clock_cont γ l).comp continuous_fst).continuousOn.mul hc).sub
    (hf.comp continuousOn_fst (fun _ ht => ht.1))

end Mix

end PeriodicFronts
