module
public import Solutions.GaugeSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A complete turn ending near the supremum of past arrival variances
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

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

open Reset


def Sample.balance (A : Sample d) (R : ℝ → ℝ) (l r : ℝ) :=
  (A.spread R r-A.spread R l)/A.ε

def Selected (A : ℕ → Sample d) (R : ℝ → ℝ) (N : ℕ → ℤ) :=
  Earlier A N ∧ ∀ i, ∀ j ≤ (A i).last, (A i).spread R ((A i).H.start j) ≤
    (A i).spread R ((diagonal A).finish N i) + (A i).ε^2

theorem Selected.along (hs : Selected A R N) (σ : ℕ → ℕ) :
    Selected (A ∘ σ) R (N ∘ σ) :=
  ⟨hs.1.along σ,fun i => hs.2 (σ i)⟩

theorem Selected.balance (hs : Selected A R N) (h : Batch A W k K) (i : ℕ) :
    -(A i).ε ≤ (A i).balance R ((diagonal A).start N i) ((diagonal A).finish N i) := by
  rw [Sample.balance,le_div_iff₀ (h.valid i).visc]
  change _ ≤ _ - (A i).spread R ((A i).H.start (N i))
  linarith only [hs.2 i _ (hs.1 i).le]

theorem UniformBatch.select_one (h : UniformBatch A W k K L C) (hr : Law d F w v)
    (i : ℕ) : ∃ n < (A i).last, ∀ j ≤ (A i).last,
      (A i).spread (Reset.ρ F w v) ((A i).H.start j) ≤
        (A i).spread (Reset.ρ F w v) ((A i).H.finish n) + (A i).ε^2 := by
  let u := fun j => (A i).spread (Reset.ρ F w v) ((A i).H.start j)
  let S := u '' Iic (A i).last
  have ha : S.Nonempty := ⟨_,mem_image_of_mem _ self_mem_Iic⟩
  have hp := sub_lt_self (sSup S) (sq_pos_of_pos (h.valid i).visc)
  obtain ⟨_,⟨n,hn,rfl⟩,he⟩ := exists_lt_of_lt_csSup ha hp
  change n ≤ (A i).last at hn
  refine ⟨n-1,by omega,fun j hj => ?_⟩
  have hl : u j ≤ sSup S := le_csSup (h.spread_bdd hr i) (mem_image_of_mem u hj)
  rw [show (A i).H.finish (n-1) = (A i).H.start n by
    simp [Twin.Coupling.finish,Twin.Coupling.start]]
  exact hl.trans (sub_lt_iff_lt_add.mp he).le

theorem UniformBatch.select (h : UniformBatch A W k K L C) (hr : Law d F w v) :
    ∃ N, Selected A (Reset.ρ F w v) N := by
  choose N he hh using h.select_one hr
  exact ⟨N,he,hh⟩


end Gauge

end PastFlow

end Attract

end PeriodicFronts
