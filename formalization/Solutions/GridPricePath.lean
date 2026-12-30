module
public import Solutions.GridPriceSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite list of segments suffices for the exact continuum test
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

def Profile.pathOK (F : Profile) (i C n : ℕ) (L : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun j => F.stepOK i j i n C)
    (fun e _ next j => F.stepOK i j e.1 e.2 C && next e.1) L

structure Path where
  finalSlope : ℕ
  knots : List (ℕ × ℕ)

def Profile.passes (F : Profile) (i C : ℕ) (K : Path) : Bool :=
  F.pathOK i C K.finalSlope K.knots 0

variable {F : Profile} {C₀ : ℕ} {L : List (ℕ × ℕ)} {K : Path}

theorem path_ok (hi : i < base) (hj : j ≤ i) (h : F.pathOK i C₀ n L j = true) :
    Partial F.weight (val i) (val C₀) (val j) (val i) := by
  induction L generalizing j with
  | nil =>
    exact (step_ok (F := F) (n := n) (r₀ := i) hi hj h).2
  | cons e L ih =>
    change (F.stepOK i j e.1 e.2 C₀ && F.pathOK i C₀ n L e.1) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨he,hh⟩ := step_ok hi hj h₁
    exact hh.join (ih he h₂)

theorem passed (hi : i < base) (h : F.passes i C₀ K = true) :
    F.weight.Fits (val i) (val C₀) := by
  have he := path_ok (F := F) (C₀ := C₀) (L := K.knots) (n := K.finalSlope) hi
    (Nat.zero_le i) h
  rw [zero] at he
  exact he

end Grid

end PeriodicFronts
