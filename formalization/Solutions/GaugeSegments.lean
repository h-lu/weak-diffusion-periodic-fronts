module
public import Solutions.GaugeClockTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior branch selection on both legs of any earlier turn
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

structure Segment (A : ℕ → Sample d) (W : Window) (N : ℕ → ℤ)
    (T U : ℕ → ℝ) (I : Set ℝ) : Prop where
  length : ∀ i, U i-T i ∈ Icc W.short W.long
  contained : ∀ i, Icc (T i) (U i) ⊆ Icc ((diagonal A).start N i) ((diagonal A).finish N i)
  field : ∀ y ∈ Ioo (0:ℝ) 1, Tendsto
    (fun i => (A i).variation.e (insideTime T U y i)) atTop (𝓝 0)
  branch : ∀ y ∈ Ioo (0:ℝ) 1, (diagonal A).Branch (insideTime T U y) I

namespace UniformBatch
variable (h₀ : UniformBatch A W k K L C)
include h₀

theorem primary_core (hs : floorS d < sLow) (N : ℕ → ℤ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ t,
      ((diagonal A).start N i+δ ≤ t → t+δ ≤ (diagonal A).middle N i →
        electric (A i).H.P.Y t ≤ eL ∧
        |PeriodicFronts.R (electric (A i).H.P.Y t)-sensor (A i).H.P.Y t| < δ) ∧
      ((diagonal A).middle N i+δ ≤ t → t+δ ≤ (diagonal A).finish N i →
        eR ≤ electric (A i).H.P.Y t ∧
        |PeriodicFronts.R (electric (A i).H.P.Y t)-sensor (A i).H.P.Y t| < δ) := by
  by_contra hn
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨τ,hτ,k,K,G,hG⟩ := ((h₀.primary ((diagonal A).start N)).along hσ).compact_readout hs
  obtain ⟨i,hi⟩ := (hG.core hs hd).exists
  exact hbad (τ i) (hi _ _ _ ((h₀.valid (σ (τ i))).fst.turn (N (σ (τ i)))))

theorem left_segment (hs : floorS d < sLow) (he : Earlier A N) :
    Segment A W N ((diagonal A).start N) ((diagonal A).middle N) (Iic eL) := by
  have h (i : ℕ) : (diagonal A).middle N i - (diagonal A).start N i ∈ Icc W.short W.long :=
    ((h₀.valid i).fst.turn (N i)).1
  refine ⟨h,fun i => Icc_subset_Icc_right ((h₀.valid i).order _).2.le,
    fun y hy => ?_,fun y hy δ hδ => ?_⟩
  · have hp := leg_margin W hy
    refine h₀.interior_field (N := fun i => 2*N i) (by intro i; have := he i; omega) hp fun i => ?_
    have ht := leg_interior (h i) hy
    exact ⟨ht.1,(le_add_of_nonneg_right hp.le).trans ht.2⟩
  have hm := leg_margin W hy
  filter_upwards [h₀.primary_core hs N (lt_min hδ hm)] with i hi
  have he := leg_interior (h i) hy
  obtain ⟨ha,hb⟩ := (hi _).1
    ((add_le_add_right (min_le_right _ _) _).trans he.1)
    ((add_le_add_right (min_le_right _ _) _).trans he.2)
  exact ⟨ha,hb.trans_le (min_le_left _ _)⟩

theorem right_segment (hs : floorS d < sLow) (he : Earlier A N) :
    Segment A W N ((diagonal A).middle N) ((diagonal A).finish N) (Ici eR) := by
  have h (i : ℕ) : (diagonal A).finish N i - (diagonal A).middle N i ∈ Icc W.short W.long :=
    ((h₀.valid i).fst.turn (N i)).2.1
  refine ⟨h,fun i => Icc_subset_Icc_left ((h₀.valid i).order _).1.le,
    fun y hy => ?_,fun y hy δ hδ => ?_⟩
  · have hp := leg_margin W hy
    refine h₀.interior_field (N := fun i => 2*N i+1) (by intro i; have := he i; omega) hp fun i => ?_
    rw [show 2*N i+1+1 = 2*(N i+1) by ring]
    have ht := leg_interior (h i) hy
    exact ⟨ht.1,(le_add_of_nonneg_right hp.le).trans ht.2⟩
  have hm := leg_margin W hy
  filter_upwards [h₀.primary_core hs N (lt_min hδ hm)] with i hi
  have he := leg_interior (h i) hy
  obtain ⟨ha,hb⟩ := (hi _).2
    ((add_le_add_right (min_le_right _ _) _).trans he.1)
    ((add_le_add_right (min_le_right _ _) _).trans he.2)
  exact ⟨ha,hb.trans_le (min_le_left _ _)⟩

end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
