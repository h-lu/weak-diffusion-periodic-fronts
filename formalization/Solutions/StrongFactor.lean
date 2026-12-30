module
public import Solutions.StrongFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Multipliers with square-integrable first and second derivatives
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

theorem bound_mul_left (hf : Continuous f) (hs : ∀ x, |f x| ≤ C)
    (hg : Bound₂ g K) : Bound₂ (fun x => f x*g x) (C*K) := by
  have hc := (abs_nonneg _).trans (hs 0)
  have hb := hg.scale C
  rw [abs_of_nonneg hc] at hb
  refine hb.mono (hf.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)

theorem bound_mul_right (hf : Bound₂ f C) (hg : Continuous g) (hs : ∀ x, |g x| ≤ K) :
    Bound₂ (fun x => f x*g x) (C*K) := by
  rw [mul_comm C]
  exact (bound_mul_left hg hs hf).congr (Eventually.of_forall fun x => mul_comm _ _)

structure Factor (f : ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  sup : ∀ x, |f x| ≤ C
  one : Bound₂ (deriv f) C
  two : Bound₂ (deriv (deriv f)) C

theorem Factor.nn (h : Factor f C) : 0 ≤ C := h.one.nn

theorem Factor.first (h : Factor f C) : ContDiff ℝ 1 (deriv f) := h.smooth.deriv'

theorem Factor.point (h : Factor f C) (x : ℝ) : |deriv f x| ≤ 2*C := by
  rw [two_mul]
  exact point_trace (fun y => (h.first.differentiable (by norm_num) y).hasDerivAt) h.one h.two x

theorem Factor.weaken (h : Factor f C) (he : C ≤ K) : Factor f K :=
  ⟨h.smooth,fun x => (h.sup x).trans he,h.one.weaken he,h.two.weaken he⟩

theorem Factor.jet (h : Factor f C) (hb : Bound₂ f K) : JetBounds f (C+K) :=
  ⟨h.smooth,hb.weaken (le_add_of_nonneg_left h.nn),h.one.weaken (le_add_of_nonneg_right hb.nn),
    h.two.weaken (le_add_of_nonneg_right hb.nn)⟩

theorem JetBounds.factor (h : JetBounds f C) : Factor f (2*C) := by
  have hi : C ≤ 2*C := by linarith only [h.nn]
  exact ⟨h.smooth,fun x => (h.point x).1,h.one.weaken hi,h.two.weaken hi⟩

theorem Factor.const (c : ℝ) : Factor (fun _ => c) |c| := by
  have h : Bound₂ (fun _ => (0:ℝ)) |c| := by
    refine ⟨MemLp.zero,?_⟩
    simp [size₂,abs_nonneg]
  refine ⟨contDiff_const,fun x => le_rfl,?_,?_⟩
  · simpa only [funext (fun x : ℝ => deriv_const x c)] using h
  · simp only [funext (fun x : ℝ => deriv_const x c),funext (fun x : ℝ => deriv_const x (0:ℝ))]
    exact h

theorem Factor.sub (hf : Factor f C) (hg : Factor g K) :
    Factor (fun x => f x-g x) (C+K) := by
  have h₁ : deriv (fun x => f x-g x) = fun x => deriv f x - deriv g x :=
    funext fun x => deriv_sub (hf.smooth.differentiable (by norm_num) x)
      (hg.smooth.differentiable (by norm_num) x)
  have h₂ : deriv (fun x => deriv f x - deriv g x) =
      fun x => deriv (deriv f) x - deriv (deriv g) x :=
    funext fun x => deriv_sub (hf.first.differentiable (by norm_num) x)
      (hg.first.differentiable (by norm_num) x)
  refine ⟨hf.smooth.sub hg.smooth,fun x => (abs_sub _ _).trans
    (add_le_add (hf.sup _) (hg.sup _)),?_,?_⟩
  · rw [h₁]
    exact hf.one.sub hg.one
  rw [h₁,h₂]
  exact hf.two.sub hg.two

end Strong

end Attract

end PeriodicFronts
