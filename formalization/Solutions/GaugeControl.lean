module
public import Solutions.GaugeEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Observation, field and clock bounds throughout the past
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

namespace Controlled
variable (h : A₀.Controlled W k K C M)
include h


theorem base_bound (hj : j < 2*A₀.last) : LinearLeg.base (A₀.H.left j)
    (Zv A₀.H A₀.ε A₀.raw A₀.clock j) M ≤ 2*M := by
  rw [h.base_eq,two_mul]
  exact add_le_add (h.entries hj.le).2 le_rfl

theorem observation (ht : t ≤ A₀.cutoff) : |A₀.obs t| ≤ 2*factor k C A₀.η*M := by
  obtain ⟨j,hj,hu⟩ := previous_le h.toReference (j := 2*A₀.last) ht
  unfold obs variation
  rw [← h.abs_z j t]
  apply (h.passage hj).z_sharp (Ioc_subset_Icc_self hu)
  · rw [h.abs_z]
    exact (h.entries hj.le).1
  change factor k C A₀.η*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h.base_bound hj) h.factor_nn]

theorem obs_le (ht : t ≤ A₀.cutoff) : |A₀.obs t| ≤ M :=
  (h.observation ht).trans ((mul_le_mul_of_nonneg_right h.effective.shrink h.error_nn).trans_eq
    (one_mul _))

theorem field (ht : t ≤ A₀.cutoff) : |A₀.variation.e t| ≤ 4*sizeX (k/2) C*M := by
  obtain ⟨j,hj,hu⟩ := previous_le h.toReference (j := 2*A₀.last) ht
  rw [variation,← h.abs_x j t]
  apply ((h.passage hj).x_all (Ioc_subset_Icc_self hu)).trans
  linarith only [mul_le_mul_of_nonneg_left (h.base_bound hj)
    (sizeX_pos (half_pos h.pos) h.positive).le]

theorem clock_bound (ht : t ≤ A₀.cutoff) : |A₀.speed t| ≤ 2*timeC (k/2) C*M := by
  obtain ⟨j,hj,hu⟩ := previous_le h.toReference (j := 2*A₀.last) ht
  apply ((h.passage hj).rate_all hu).trans
  linarith only [mul_le_mul_of_nonneg_left (h.base_bound hj)
    (timeC_pos (half_pos h.pos) h.positive).le]

theorem decay (hj : j < 2*A₀.last) (ht : t ∈ A₀.H.P.legSet j) :
    |(t-A₀.H.P.hit j)*A₀.variation.e t| ≤
      fieldLoss (k/2) W.long (4*sizeX (k/2) C*M) (2*timeC (k/2) C*M)
        (2*factor k C A₀.η*M) A₀.η := by
  have h₁ := sizeX_pos (half_pos h.pos) h.positive
  have h₂ := timeC_pos (half_pos h.pos) h.positive
  have h₃ := h.factor_nn
  have h₄ := h.error_nn
  have hp := h.passage hj
  have hl : t-A₀.H.P.hit j ≤ W.long :=
    (sub_le_sub ht.2 (le_refl _)).trans (h.fst.duration j).2
  have hu : A₀.H.a j ≤ A₀.cutoff := hp.path.time.2.le.trans (h.turn hj)
  rw [abs_mul,variation,← h.abs_x j t,← abs_mul]
  apply hp.elapsed (W.pos.trans_le W.ordered).le (by positivity) (by positivity)
    (by positivity) ht hl
  · intro u hs
    rw [h.abs_x]
    exact h.field (hs.2.trans hu)
  · intro u hs
    rw [h.abs_z]
    exact h.observation (hs.2.trans hu)
  exact fun u hs => h.clock_bound (hs.2.le.trans hu)


end Controlled

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
