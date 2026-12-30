module
public import Solutions.PastStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Heat equations of the normalized approximants on arbitrary fixed intervals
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

def Vector.transport (A : Vector) (E : ℝ → ℝ) (n m : ST) : ST := fun t x =>
  F (E t)*(1-n t x-m t x)*A.h t x + 28*A.e t*(m t x*(1-m t x))

def Family.currents (P : Family d) (Φ : ℝ → X d) (n : ST) (i : ℕ) :=
  (P.vectors Φ n i).transport (electric (P.Y i)) (P.u i) (Family.refN n (P.phase i))

theorem Family.currents_eq (P : Family d) (Φ : ℝ → X d) (n : ST) (i : ℕ) :
    P.currents Φ n i = scaled (P.a i) (currentAt (P.Y i) (P.u i))
      (Family.refN (currentAt Φ n) (P.phase i)) := by
  funext t x
  simp only [currents,Vector.transport,vectors,secant,scaled,currentAt,Family.refN,flux,
    Function.comp_apply,electric,translates,F]
  ring

namespace Batch

theorem window (B : Batch d) (hε : 0 < ε) (hη : 0 < η)
    (hs : 0 < i*T+s) (ht : 0 < t) :
    let P := B.family T hε hη
    Step ε t (Family.refN (P.u i) s) (Family.refN (currentAt (P.Y i) (P.u i)) s) := by
  refine (step_evolve hε hη (base ((B.chain i).state i)) hs ht).congr ht ?_ ?_
  · intro r _
    simp only [family,Family.refN,add_assoc]
  intro r _
  funext x
  simp only [family,Family.refN,currentAt,flux,Function.comp_apply,electric,translates,add_assoc]

theorem steps (B : Batch d) (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : ClassicalDensity ε univ Φ n) (hT : 0 < T) (s : ℝ) (ht : 0 < t) :
    let P := B.family T hε hη
    ∀ᶠ i in horizon, Step ε t (Family.refN (P.vectors Φ n i).h s)
      (Family.refN (P.currents Φ n i) s) := by
  let P := B.family T hε hη
  obtain ⟨j,hj⟩ := exists_nat_gt (-s/T)
  filter_upwards [horizon_le (eventually_ge_atTop j)] with i hi
  have hv : 0 < i*T+s := by
    linarith only [(div_lt_iff₀ hT).mp hj,
      mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ i by exact_mod_cast hi) hT.le]
  have he := (B.window hε hη hv ht).scaled
    (step_reference hε hη hc hn (P.phase i+s) ht) hε ht (P.a i)
  change Step ε t (Family.refN (P.vectors Φ n i).h s) (Family.refN (P.currents Φ n i) s)
  rw [Family.currents_eq]
  apply he.congr ht
  · intro r _
    funext x
    change 4 * (P.u i (s+r) x - n (P.phase i+s+r) x) / P.a i =
      4 * (P.u i (s+r) x - n (P.phase i+(s+r)) x) / P.a i
    rw [add_assoc]
  intro r _
  funext x
  simp only [Family.refN,scaled,add_assoc,P]

end Batch

end PastFlow

end Attract

end PeriodicFronts
