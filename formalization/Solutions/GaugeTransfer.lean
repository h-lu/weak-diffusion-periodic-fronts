module
public import Solutions.GaugeSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounded convergence restricted to a leg and transfer of sensor tests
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

theorem segment_zero {J : ℕ → ℝ → ℝ} (hw : ∀ i, U i-T i ∈ Icc W.short W.long)
    (hi : ∀ i, IntegrableOn (J i) (Icc (T i) (U i)))
    (hb : ∀ i, ∀ t ∈ Icc (T i) (U i), |J i t| ≤ C)
    (ht : ∀ y ∈ Ioo (0:ℝ) 1, Tendsto (fun i => J i (insideTime T U y i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in Icc (T i) (U i), J i t) atTop (𝓝 0) := by
  have ha (i : ℕ) := sub_pos.mp (W.pos.trans_le (hw i).1)
  have hl := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fun i y => J i (insideTime T U y i))
    (f := fun _ => 0) (fun _ => C)
    (fun i => (leg_rescaled (ha i) (hi i)).aestronglyMeasurable)
    (integrableOn_const measure_Ioo_lt_top.ne)
    (fun i => (ae_restrict_mem measurableSet_Ioo).mono fun y hy => by
      have hm := leg_margin W hy
      have he := leg_interior (hw i) hy
      rw [Real.norm_eq_abs]
      exact hb i _ ⟨(le_add_of_nonneg_right hm.le).trans he.1,
        (le_add_of_nonneg_right hm.le).trans he.2⟩)
    ((ae_restrict_mem measurableSet_Ioo).mono ht)
  rw [integral_zero] at hl
  have hc (i : ℕ) : |U i-T i| ≤ W.long := by
    rw [abs_of_pos (sub_pos.mpr (ha i))]
    exact (hw i).2
  refine (small_mul_bounded hl (Eventually.of_forall hc)).congr fun i => ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha i).le,leg_integral]
  rfl

namespace Batch
variable (h : Batch A W k K)
include h

theorem sample_turn (N : ℕ → ℤ) :
    SampleTurn ((diagonal A).primary ((diagonal A).start N)) W 0
      ((diagonal A).start N) ((diagonal A).middle N) ((diagonal A).finish N) :=
  ⟨fun i => (h.valid i).fst.turn (N i),origin_time ((diagonal A).primary ((diagonal A).start N))⟩

theorem transfer (hs : Station d F) (hw : Speed w) (N : ℕ → ℤ) (hg : ContinuousOn g band) :
    Tendsto (fun i => ∫ t in Icc ((diagonal A).start N i) ((diagonal A).finish N i),
      (diagonal A).observed g i t) atTop (𝓝 (∫ s in band, w s*F.j s*g s)) :=
  hs.transfer hw (h.primary _) (h.sample_turn N) (sensor_test (h.primary _) hg)

end Batch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
