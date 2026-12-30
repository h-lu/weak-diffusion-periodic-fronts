module
public import Solutions.GridPricePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A segment of the reference-point partition
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def Profile.endOK (F : Profile) (i j n C : ℕ) : Bool :=
  let S := F.price i n j
  decide (S.plus.hi ≤ downMul C C + S.minus.lo)

def Profile.stepOK (F : Profile) (i l r n C : ℕ) : Bool :=
  decide (r ≤ i) && F.endOK i l n C && F.endOK i r n C

def Partial (D : MeanTrace.Weight) (z C l r : ℝ) :=
  ∀ x ∈ Icc l r, ∃ u v k, 0 ≤ u ∧ v ≤ z ∧ x ∈ Icc u v ∧
    MeanTrace.price z D.a D.b (D.total z) k u ≤ C^2 ∧
    MeanTrace.price z D.a D.b (D.total z) k v ≤ C^2

variable {F : Profile} {l₀ r₀ C₀ : ℕ}

theorem end_ok (hi : i < base) (hj : j ≤ i) (h : F.endOK i j n C₀ = true) :
    MeanTrace.price (val i) F.weight.a F.weight.b (F.weight.total (val i))
      (val n-2) (val j) ≤ (val C₀)^2 :=
  (F.price_hit hi hj n).upper (grid C₀).sq (of_decide_eq_true h)

theorem step_ok (hi : i < base) (hl : l₀ ≤ i) (h : F.stepOK i l₀ r₀ n C₀ = true) :
    r₀ ≤ i ∧ Partial F.weight (val i) (val C₀) (val l₀) (val r₀) := by
  simp only [Profile.stepOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hr,ha⟩,hb⟩ := h
  exact ⟨hr,fun _ hx => ⟨_,_,val n-2,nn _,mono hr,hx,end_ok hi hl ha,end_ok hi hr hb⟩⟩

theorem Partial.join {D : MeanTrace.Weight}
    (h₁ : Partial D z C l t) (h₂ : Partial D z C t r) : Partial D z C l r :=
  MeanTrace.passed_join t h₁ h₂

end Grid

end PeriodicFronts
