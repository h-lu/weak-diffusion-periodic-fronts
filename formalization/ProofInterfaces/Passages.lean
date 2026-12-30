module
public import ProofInterfaces.Evolution

/-!
# Open proof obligations for §§3–4

Stationary root counts, passage sections and the non-oscillatory alternative.
The time indices below run over the integers in both directions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
variable {d : ℝ}

/-- Steady field roots expressed in the positive compression variable A of (3.1). -/
def roots (d ε : ℝ) : Set ℝ :=
  {A | 0 < A ∧ R (-A / 7) =
    floorS d + 4 * ε / A * Real.log (1 + Real.exp (-A * |d| / ε))}

/-- The logistic solution and its field. -/
def Logistic (ε A : ℝ) (x : X d) : Prop :=
  field (base x) = -A / 7 ∧ density (base x) =ᵐ[volume]
    (fun z => 1 / (1 + Real.exp (-(A / ε) * (z - d))))

/-- No singular or additional steady states may be discarded in the reduction. -/
def SteadyGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η →
    (∀ x ∈ equilibria d ε η, ∃! A : ℝ, A ∈ roots d ε ∧ Logistic ε A x) ∧
    ∀ A ∈ roots d ε, ∃! x : X d, x ∈ equilibria d ε η ∧ Logistic ε A x

/-- Scalar counts, including the two one-sided roots at the lower fold. -/
def RootsGoal : Prop :=
  ∀ d : ℝ, ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Ioo (0 : ℝ) a,
    (floorS d < sLow → (roots d ε).encard = 1) ∧
    (sLow ≤ floorS d → floorS d < sZero → (roots d ε).encard = 3) ∧
    (sZero ≤ floorS d → (roots d ε).encard = 1)

/-- A fixed left arrival between the simple outer root at sHigh and eL. -/
def jMinus : ℝ := -(3 / 50) - 3 / (2 * Real.sqrt 10)

/-- The corresponding right arrival between eR and the simple root at sLow. -/
def jPlus : ℝ := -(3 / 50) + 3 / (2 * Real.sqrt 10)

/-- Outside branches exist and the choices of arrival sections are legitimate. -/
def BranchGoal : Prop :=
  ∃ m p : ℝ → ℝ, Outer m p ∧ m sHigh < jMinus ∧ jMinus < eL ∧
    eR < jPlus ∧ jPlus < p sLow ∧
    (∀ s ∈ band, F (m s) < 0 ∧ 0 < F (p s)) ∧
    IntegrableOn (deriv (speedSum m p)) band

/-- Uniform passage bounds and an error depending on both parameters. -/
structure Window where
  short : ℝ
  long : ℝ
  error : ℝ → ℝ → ℝ
  pos : 0 < short
  ordered : short ≤ long
  small : Vanishes error

/-- A single pair of successive first hits. The previous section is already
beyond the opposite fold. Reversals before the next hit are allowed. -/
def Turn (W : Window) (ε η : ℝ) (Y : ℝ → X d) (a b c : ℝ) : Prop :=
  b - a ∈ Icc W.short W.long ∧ c - b ∈ Icc W.short W.long ∧
  electric Y a = jMinus ∧ deriv (electric Y) a < 0 ∧
  electric Y b = jPlus ∧ 0 < deriv (electric Y) b ∧
  electric Y c = jMinus ∧ deriv (electric Y) c < 0 ∧
  (∀ t ∈ Ioo a b, electric Y t < jPlus) ∧
  (∀ t ∈ Ioo b c, jMinus < electric Y t) ∧
  |sensor Y a - sHigh| ≤ W.error ε η ∧ |sensor Y b - sLow| ≤ W.error ε η ∧
  |sensor Y c - sHigh| ≤ W.error ε η

/-- Positive lower bounds on durations force the arrival times to escape at both ends. -/
def Visits (W : Window) (ε η : ℝ) (Y : ℝ → X d) : Prop :=
  ∃ left right : ℤ → ℝ, ∀ i, Turn W ε η Y (left i) (right i) (left (i + 1))

/-- The full alternating class of §4, with a compact invariant closure.
No periodicity, finite number of turns, or common period is imposed. -/
def Alternating (W : Window) (ε η : ℝ) (Y : ℝ → X d) : Prop :=
  let K := closure (range Y)
  IsCompact K ∧ CompleteIn ε η K Y ∧ Visits W ε η Y ∧
  ∀ x ∈ K, ∃ Z : ℝ → X d, CompleteIn ε η K Z ∧ Z 0 = x ∧ Visits W ε η Z

/-- A single equilibrium as the whole forward limit set. -/
def Settled (ε η : ℝ) (U : Evolution d) (q : D d) : Prop :=
  ∃ x ∈ equilibria d ε η, omega U q = {x}

/-- A possibly nontrivial limit set near the middle intersection. -/
def Middle (K : Set (X d)) (δ : ℝ) : Prop :=
  ∀ x ∈ K, |field (base x)| + |observe (base x) - sZero| ≤ δ

/-- Lemma 3.1 together with the one-sided alternatives in §3.3. The same
error can dominate both the middle deviation and arrival errors. -/
def ItineraryGoal : Prop :=
  ∀ d : ℝ, ∃ W : Window, Small fun ε η =>
    ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d,
      Settled ε η U q ∨
      (floorS d < sZero ∧ Middle (omega U q) (W.error ε η)) ∨
      (floorS d < sLow ∧ ∃ Y : ℝ → X d, Alternating W ε η Y ∧ range Y ⊆ omega U q)

/-- Lemma 4.2 in its sequential form, without fixing a relation between ε and η. -/
def MiddleGoal : Prop :=
  ∀ d : ℝ, floorS d < sZero → ∀ ε η δ : ℕ → ℝ, Approach ε η → Tendsto δ atTop (𝓝 0) →
    ∀ U : ℕ → Evolution d, ∀ q : ℕ → D d,
      (∀ i, Dynamics (ε i) (η i) (U i) ∧ Middle (omega (U i) (q i)) (δ i)) →
        ∀ᶠ i in atTop, Settled (ε i) (η i) (U i) (q i)

/-- A periodic representative constructed by the first return. Recording
the section times pins the passage used in the one-turn estimate. -/
def FirstReturn (W : Window) (ε η : ℝ) (Φ : ℝ → X d) (T : ℝ) : Prop :=
  Orbit ε η Φ ∧ Alternating W ε η Φ ∧ LeastPeriod Φ T ∧ Circuit Φ T ∧
    ∃ a b : ℝ, Turn W ε η Φ a b (a + T)

/-- Proposition 3.2 with its first return and the estimates on its invariant closure. -/
def ExistenceGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∃ W : Window, Small fun ε η =>
    ∃ Φ : ℝ → X d, ∃ T : ℝ, FirstReturn W ε η Φ T

end PeriodicFronts.Plan
