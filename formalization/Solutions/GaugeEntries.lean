module
public import Solutions.GaugeElapsed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Contraction of arrival errors on a left half-line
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

namespace Sample
variable {A₀ : Sample d}


def factor (k C η : ℝ) := nextC (k/2) C*(root η)^2

structure Effective (k C η : ℝ) : Prop where
  small : Conditions (k/2) C η (root η)
  shrink : 2*factor k C η ≤ 1

theorem effective_ev (hk : 0 < k) (C : ℝ) :
    Small fun _ η => Effective k C η := by
  have h₁ := sq_zero.const_mul (2*nextC (k/2) C)
  rw [mul_zero] at h₁
  apply small_iff.mpr
  filter_upwards [(conditions_ev (half_pos hk) C).ev,h₁.eventually_lt_const one_pos] with p hc hs
  exact ⟨hc,by rw [factor,← mul_assoc]; exact hs.le⟩

def cost (A : Sample d) (j : ℤ) := |A.obs (A.H.P.hit j)|

structure Controlled (A : Sample d) (W : Window) (k K C M : ℝ) : Prop extends A.Valid W k K where
  effective : Effective k C A.η
  positive : 0 < C
  error_nn : 0 ≤ M
  driven : ∀ j < 2*A.last, Driven (k/2) C M (A.H.left j)
    (Xv A.H A.ε A.raw A.clock j) (Zv A.H A.ε A.raw A.clock j) (Vv A.H A.ε A.raw A.clock j)

namespace Controlled
variable (h : A₀.Controlled W k K C M)
include h

theorem passage (hj : j < 2*A₀.last) :
    LinearLeg (k/2) C M A₀.η (root A₀.η) (A₀.H.left j) (A₀.H.a j) (A₀.H.b j) (A₀.H.c j)
      (Xv A₀.H A₀.ε A₀.raw A₀.clock j) (Zv A₀.H A₀.ε A₀.raw A₀.clock j)
      (Vv A₀.H A₀.ε A₀.raw A₀.clock j) A₀.speed :=
  h.leg ((h.turn hj).trans h.past) h.effective.small h.positive h.error_nn (h.driven _ hj)

theorem factor_nn : 0 ≤ factor k C A₀.η :=
  mul_nonneg (nextC_pos (half_pos h.pos) h.positive).le (sq_nonneg _)

theorem base_eq (j : ℤ) : LinearLeg.base (A₀.H.left j)
    (Zv A₀.H A₀.ε A₀.raw A₀.clock j) M = A₀.cost j+M := by
  rw [LinearLeg.base,h.abs_z]
  rfl

theorem next (hj : j < 2*A₀.last) :
    A₀.cost (j+1) ≤ factor k C A₀.η*(A₀.cost j+M) := by
  have hv := (h.passage hj).next
  rw [h.abs_z,h.base_eq] at hv
  exact hv

theorem entries (hj : j ≤ 2*A₀.last) :
    A₀.cost j ≤ 2*factor k C A₀.η*M ∧ A₀.cost j ≤ M := by
  let e := fun i => if i ≤ 2*A₀.last then A₀.cost i else 0
  have hn (i) : 0 ≤ e i := by
    unfold e
    split
    · exact abs_nonneg _
    exact le_rfl
  have hb : BddAbove (range e) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    unfold e
    split
    · exact h.observed (h.fst.inc.monotone (by assumption))
    exact zero_le_one
  have hs (i) : e (i+1) ≤ factor k C A₀.η*(e i+M) := by
    by_cases hi : i+1 ≤ 2*A₀.last
    · simpa only [e,ite_eq_left hi,ite_eq_left (show i ≤ 2*A₀.last by omega)] using
        h.next (show i < 2*A₀.last by omega)
    rw [show e (i+1) = 0 by simp only [e,ite_eq_right hi]]
    exact mul_nonneg h.factor_nn (add_nonneg (hn i) h.error_nn)
  have hh := Twin.Coupling.doubly_infinite hb hn h.factor_nn h.effective.shrink h.error_nn hs j
  rwa [show e j = A₀.cost j by simp only [e,ite_eq_left hj]] at hh

end Controlled


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
