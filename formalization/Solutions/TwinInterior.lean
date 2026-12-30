module
public import Solutions.TwinLegLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior samples of left and right legs select the prescribed outer branches
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

def Family.charge (A : Family d) (U : ℕ → ℝ) (i : ℕ) := electric (A.H i).P.Y (U i)

def Family.Branch (A : Family d) (U : ℕ → ℝ) (I : Set ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, A.charge U i ∈ I ∧
    |PeriodicFronts.R (A.charge U i) - A.sensed U i| < δ

structure Family.Segment (A : Family d) (W : Window) (N : ℕ → ℤ)
    (T U : ℕ → ℝ) (I : Set ℝ) : Prop where
  length : ∀ i, U i-T i ∈ Icc W.short W.long
  contained : ∀ i, Icc (T i) (U i) ⊆ Icc (A.start N i) (A.finish N i)
  field : ∀ y ∈ Ioo (0:ℝ) 1, Tendsto
    (fun i => (A.H i).nE (insideTime T U y i)) atTop (𝓝 0)
  branch : ∀ y ∈ Ioo (0:ℝ) 1, A.Branch (insideTime T U y) I

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem primary_core (hs : floorS d < sLow) (N : ℕ → ℤ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ t,
      (A.start N i+δ ≤ t → t+δ ≤ A.middle N i →
        electric (A.H i).P.Y t ≤ eL ∧
        |PeriodicFronts.R (electric (A.H i).P.Y t)-sensor (A.H i).P.Y t| < δ) ∧
      (A.middle N i+δ ≤ t → t+δ ≤ A.finish N i →
        eR ≤ electric (A.H i).P.Y t ∧
        |PeriodicFronts.R (electric (A.H i).P.Y t)-sensor (A.H i).P.Y t| < δ) := by
  by_contra hn
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨τ,hτ,k,K,G,hG⟩ := ((h₀.primary_legal (A.start N)).along hσ).compact_readout hs
  obtain ⟨i,hi⟩ := (hG.core hs hd).exists
  exact hbad (τ i) (hi _ _ _ ((h₀.good (σ (τ i))).fst.turn (N (σ (τ i)))))

theorem left_segment (hs : floorS d < sLow) (N : ℕ → ℤ) :
    A.Segment W N (A.start N) (A.middle N) (Iic eL) := by
  have h (i : ℕ) : A.middle N i - A.start N i ∈ Icc W.short W.long :=
    ((h₀.good i).fst.turn (N i)).1
  refine ⟨h,fun i => Icc_subset_Icc_right ((h₀.good i).order _).2.le,
    fun y hy => ?_,fun y hy δ hδ => ?_⟩
  · have hp := leg_margin W hy
    refine h₀.interior_field (N := fun i => 2*N i) hp fun i => ?_
    have ht := leg_interior (h i) hy
    exact ⟨ht.1,(le_add_of_nonneg_right hp.le).trans ht.2⟩
  have hm := leg_margin W hy
  filter_upwards [h₀.primary_core hs N (lt_min hδ hm)] with i hi
  have he := leg_interior (h i) hy
  obtain ⟨ha,hb⟩ := (hi _).1
    ((add_le_add_right (min_le_right _ _) _).trans he.1)
    ((add_le_add_right (min_le_right _ _) _).trans he.2)
  exact ⟨ha,hb.trans_le (min_le_left _ _)⟩

theorem right_segment (hs : floorS d < sLow) (N : ℕ → ℤ) :
    A.Segment W N (A.middle N) (A.finish N) (Ici eR) := by
  have h (i : ℕ) : A.finish N i - A.middle N i ∈ Icc W.short W.long :=
    ((h₀.good i).fst.turn (N i)).2.1
  refine ⟨h,fun i => Icc_subset_Icc_left ((h₀.good i).order _).1.le,
    fun y hy => ?_,fun y hy δ hδ => ?_⟩
  · have hp := leg_margin W hy
    refine h₀.interior_field (N := fun i => 2*N i+1) hp fun i => ?_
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

end Family.Valid

end Twin

end PeriodicFronts
