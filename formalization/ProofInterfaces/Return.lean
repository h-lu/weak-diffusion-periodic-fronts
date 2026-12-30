module
public import ProofInterfaces.Averaging

/-!
# Open proof obligations for §8

Weighted mixing, two passage clocks, uniqueness and passage to the period
limit. The corresponding past obstruction for physical first variations is
in ProofInterfaces.Linear.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- Pointwise part of the norm at the start of §8. -/
def levelSup (α : ℝ) (g : ℝ → ℝ) (y : ℝ) := (1 - y) ^ α * |B y * g y|

def SizeFinite (α : ℝ) (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun y => (1 - y) ^ α * |g y|) levels ∧
  BddAbove (levelSup α g '' levels)

def levelSize (α : ℝ) (g : ℝ → ℝ) :=
  (∫ y in levels, (1 - y) ^ α * |g y|) + sSup (levelSup α g '' levels)

/-- Centering for both the source and the evolving density. -/
def Centered (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun y => (1 - y) * g y) levels ∧ (∫ y in levels, (1 - y) * g y) = 0

/-- The coefficient is recorded as a function a(t,y) and differentiated in ξ. -/
def diffusion (a : ℝ → ℝ → ℝ) (t y : ℝ) := B y ^ 2 * a t y

/-- Finite intervals with a finite set of changes of clock. Values at the
changes are immaterial to the equation, and the solution remains continuous. -/
def Reset (α k K l r : ℝ) (a g j : ℝ → ℝ → ℝ) : Prop :=
  ∃ cuts : Finset ℝ, ∃ M : ℝ,
    ContinuousOn (Function.uncurry g) (Icc l r ×ˢ Ioo (-1 : ℝ) 1) ∧
    (∀ v ∈ ({a, g, j} : Set (ℝ → ℝ → ℝ)),
      ContDiffOn ℝ ∞ (Function.uncurry v) ((Ioo l r \ ↑cuts) ×ˢ Ioo (-1 : ℝ) 1)) ∧
    IntegrableOn (fun t => levelSize α (j t)) (Icc l r) ∧
    (∀ t ∈ Icc l r, Centered (g t) ∧ SizeFinite α (g t) ∧ levelSize α (g t) ≤ M ∧
      Centered (j t) ∧ SizeFinite α (j t) ∧ levelSize α (j t) ≤ M ∧
      (∀ y ∈ levels, g t (-y) = g t y ∧ a t (-y) = a t y ∧ j t (-y) = j t y) ∧
      (∀ ξ : ℝ, let u := fun x => a t (Real.tanh x)
        k ≤ u ξ ∧ u ξ ≤ K ∧ |deriv u ξ| + |deriv (deriv u) ξ| ≤ K)) ∧
    ∀ t ∈ Ioo l r, t ∉ cuts →
      ContDiffOn ℝ 2 (a t) (Ioo (-1 : ℝ) 1) ∧ ContDiffOn ℝ 2 (g t) (Ioo (-1 : ℝ) 1) ∧
      ∀ y ∈ levels, let v := fun x => diffusion a t x * g t x
        HasDerivAt (fun b => g b y) (deriv (deriv v) y + 2 * v 0 + j t y) t

/-- Lemma 8.1 for the regular, piecewise smooth solutions used on finite spans. -/
def MixingGoal : Prop :=
  ∀ α ∈ Ioo (0 : ℝ) 1, ∀ k K : ℝ, 0 < k → k ≤ K →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ l r : ℝ, l < r → ∀ a g j, Reset α k K l r a g j →
      levelSize α (g r) ≤ C * Real.exp (-γ * (r-l)) * levelSize α (g l) +
        C * ∫ t in Icc l r, Real.exp (-γ * (r-t)) * levelSize α (j t)

/-- Physical passage, with side equal to −1 on the left and +1 on the right. -/
structure Leg (d : ℝ) where
  Y : ℝ → X d
  Q : Positions
  z : ℝ → ℝ
  start : ℝ
  stop : ℝ

def Leg.On (P : Leg d) (W : Window) (ε η i : ℝ) : Prop :=
  Alternating W ε η P.Y ∧ InverseFlow ε P.Y P.Q P.z ∧
  ((i = -1 ∧ ∃ t, Turn W ε η P.Y P.start P.stop t) ∨
    (i = 1 ∧ ∃ t, Turn W ε η P.Y t P.start P.stop))

/-- Landing ends at the first hit of the midpoint between section and fold. -/
def Leg.Landing (P : Leg d) (i a : ℝ) : Prop :=
  let e := if i = -1 then (jMinus + eL) / 2 else (jPlus + eR) / 2
  a ∈ Ioo P.start P.stop ∧ electric P.Y a = e ∧
  (∀ t ∈ Ico P.start a, electric P.Y t ≠ e) ∧
  (∀ t ∈ Icc P.start a, 0 < i * deriv (sensor P.Y) t) ∧
  ∀ t ∈ Icc a P.stop, 0 < -i * deriv (electric P.Y) t

/-- Match normalized observation increments first, then match the field. -/
def Matched (P R : Leg d) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc P.start P.stop) ∧ StrictMonoOn u (Icc P.start P.stop) ∧
  u P.start = R.start ∧ u a = b ∧ u P.stop = R.stop ∧
  (∀ t ∈ Icc P.start a,
    (sensor P.Y t - sensor P.Y P.start) / (sensor P.Y a - sensor P.Y P.start) =
    (sensor R.Y (u t) - sensor R.Y R.start) / (sensor R.Y b - sensor R.Y R.start)) ∧
  ∀ t ∈ Icc a P.stop, electric P.Y t = electric R.Y (u t)

/-- The three bounds in Lemma 8.2. Any valid upper bound on the matched
profile error can be used, with a finite uniform bound required to exist. -/
def ClockBounds (P R : Leg d) (η C a b : ℝ) (u : ℝ → ℝ) : Prop :=
  let q := |sensor P.Y P.start - sensor R.Y R.start|
  let diff := fun t => fun y => centered R.Q (u t) y - centered P.Q t y
  let sizes := fun t => levelSize (3 / 4) (diff t)
  (∀ t ∈ Icc P.start P.stop, SizeFinite (3 / 4) (diff t)) ∧
  BddAbove (sizes '' Icc P.start P.stop) ∧
  ∀ M : ℝ, (∀ t ∈ Icc P.start P.stop, sizes t ≤ M) →
    |sensor P.Y a - sensor R.Y b| ≤ C * η * (q + M) ∧
    (∀ t ∈ Ioo P.start P.stop, t ≠ a → DifferentiableAt ℝ u t ∧
      |shift P.Q t - shift R.Q (u t)| + |1 - deriv u t| ≤ C * (q + M)) ∧
    |sensor P.Y P.stop - sensor R.Y R.stop| ≤ C * η ^ ((2 : ℝ) / 3) * (q + M)

/-- Finite-difference clock lemma on independently chosen histories. -/
def ClocksGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W V : Window, ∃ C : ℝ, 0 < C ∧
    Small fun ε η => ∀ i : ℝ, ∀ P R : Leg d, P.On W ε η i → R.On V ε η i →
      ∃ a b : ℝ, ∃ u : ℝ → ℝ, P.Landing i a ∧ R.Landing i b ∧
        Matched P R a b u ∧ ClockBounds P R η C a b u

/-- Finite-difference assertion of Proposition 8.3. The two sets of uniform
constants may differ, for example those from the itinerary and existence cuts. -/
def TurnUniquenessGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W V : Window, Small fun ε η =>
    ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z → SameOrbit Y Z

/-- Pass from the subsequence estimates to the positive-quadrant limit for
the actual first return. The potential assertion ranges over every phase. -/
def FirstPeriodGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ w, Speed w → ∀ f, Anchor d w f →
    ∀ W : Window, ∀ δ : ℝ, 0 < δ → ∀ b ∈ levels, Small fun ε η =>
      ∀ Φ : ℝ → X d, ∀ T : ℝ, FirstReturn W ε η Φ T →
        |T - f.travel w| < δ ∧ ∀ t : ℝ, ∃ Q, InverseAt (Φ t) Q ∧
          ∀ y ∈ Icc (0 : ℝ) b, |potential Q y - f.M y| < δ

end PeriodicFronts.Plan
