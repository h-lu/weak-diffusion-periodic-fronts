module
public import Solutions.PastMildLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth coefficient fields for the linear spatial bootstrap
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

structure Coefficient (u : ST) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  strips : ∀ j, OnStrips (spaceJet u j)

namespace Coefficient
variable {v : ST}

theorem jet_eq (v : ST) (i : ℕ) : spaceJet v i = SpaceJet.dx i v :=
  funext fun t => spaceJet_iterated v i t

theorem dx (h : Coefficient v) : Coefficient (spatialD v) := by
  have he : spatialD v = SpaceJet.dx 1 v := jet_eq v 1
  refine ⟨he.symm ▸ SpaceJet.smooth_partial h.smooth,fun j => ?_⟩
  rw [show spaceJet (spatialD v) j = spaceJet v (j+1) from
    (Function.iterate_succ_apply spatialD j v).symm]
  exact h.strips _

theorem deriv (h : Coefficient v) : SpatialDeriv v (spatialD v) := by
  have hh (t : ℝ) : ContDiff ℝ ∞ (v t) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  exact fun t _ x => ((hh t).differentiable (by simp) x).hasDerivAt

theorem of_field (hf : ContDiff ℝ ∞ f) : Coefficient (fun t _ => f t) := by
  have hz (j : ℕ) : spaceJet (fun t _ => f t) (j+1) = fun _ _ => 0 := by
    induction j with
    | zero => ext t x; simp [spaceJet_succ,spatialD]
    | succ j ih => rw [spaceJet_succ,ih]; ext t x; simp [spatialD]
  refine ⟨hf.comp contDiff_fst,fun j => ?_⟩
  cases j with
  | zero => exact OnStrips.coeff hf.continuous.continuousOn
  | succ j => rw [hz]; exact OnStrips.const 0

theorem const (x : ℝ) : Coefficient (fun _ _ => x) :=
  of_field contDiff_const

end Coefficient

end PastFlow

end Attract

end PeriodicFronts
