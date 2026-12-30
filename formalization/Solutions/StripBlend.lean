module
public import Solutions.StripEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous spatial derivatives for a time-dependent linear combination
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

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


def Blend (n : ST) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ST, ContDiff ℝ ∞ (Function.uncurry a) ∧ ContDiff ℝ ∞ (Function.uncurry b) ∧
    ∀ t x, n t x = a t x+f t*b t x

theorem slice (h : ContDiff ℝ ∞ (Function.uncurry n)) : Smooth n :=
  fun _ => h.comp (contDiff_const.prodMk contDiff_id)

theorem Blend.spatial (h : Blend n f) : Smooth n := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  intro t
  rw [show n t = _ from funext (he t)]
  exact (slice ha t).add (contDiff_const.mul (slice hb t))

theorem iter_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun u => f u + c*g u) x =
      iteratedDeriv i f x + c*iteratedDeriv i g x := by
  change iteratedDeriv i (f + fun u => c*g u) x = _
  rw [iteratedDeriv_add (hf.of_le (by simp)).contDiffAt
    (((contDiff_const (c := c)).mul hg).of_le (by simp)).contDiffAt,
    iteratedDeriv_const_mul_field]

theorem Blend.joint (h : Blend n f) (hc : Continuous f) (i : ℕ) :
    Continuous (Function.uncurry (dx i n)) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have hu : Function.uncurry (dx i n) = fun z : ℝ × ℝ =>
      dx i a z.1 z.2 + f z.1*dx i b z.1 z.2 := by
    ext ⟨t,x⟩
    simp only [Function.uncurry_apply_pair,dx,show n t = _ from funext (he t)]
    exact iter_add (slice ha t) (slice hb t) _ _ _
  rw [hu]
  exact (smooth_space ha i).continuous.add
    ((hc.comp continuous_fst).mul (smooth_space hb i).continuous)

def temporal (n : ST) (t x : ℝ) := fderiv ℝ (Function.uncurry n) (t,x) (1,0)

theorem temporal_smooth (h : ContDiff ℝ ∞ (Function.uncurry n)) : Smooth (temporal n) :=
  slice ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem temporal_deriv (h : ContDiff ℝ ∞ (Function.uncurry n)) (t x : ℝ) :
    HasDerivAt (fun u => n u x) (temporal n t x) t :=
  deriv_time_component (f := Function.uncurry n) (h.differentiable (by simp) (t,x))


end Interior

end PastFlow

end Attract

end PeriodicFronts
