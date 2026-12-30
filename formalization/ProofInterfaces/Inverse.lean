module
public import ProofInterfaces.Passages
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Inverse profiles and estimates on alternating trajectories

All spatial derivatives are with respect to y except the last bounds, where the
argument of the rescaled function is ξ. Section 2 uses physical time. The
last bounds use diffusion time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- Inverse positions have physical time as their first argument. -/
abbrev Positions := ℝ → ℝ → ℝ

/-- r in (2.5). -/
def shift (Q : Positions) (t : ℝ) : ℝ := 2 * ∫ y in levels, Q t y

/-- v in (2.5). -/
def slope (Q : Positions) (t : ℝ) : ℝ → ℝ := deriv (Q t)

/-- p in (2.5), on the interior of the density range. -/
def inverseSlope (Q : Positions) (t y : ℝ) := 1 / slope Q t y

/-- Centered inverse slope u in (2.8). -/
def centered (Q : Positions) (t y : ℝ) := slope Q t y - shift Q t

/-- Equations (2.5)–(2.8) on the smooth odd extension. z is the actual
crossing, determined by the density of the physical solution. -/
def InverseFlow (ε : ℝ) (Y : ℝ → X d) (Q : Positions) (z : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry Q) (univ ×ˢ Ioo (-1 : ℝ) 1) ∧
  Continuous z ∧ ∀ t : ℝ,
    InverseAt (Y t) (Q t) ∧ MonotoneOn (slope Q t) levels ∧
    z t ∈ levels ∧ Q t (z t) = |d| ∧
    IntegrableOn (fun y => (1 - y) * slope Q t y) levels ∧
    shift Q t = 2 * (∫ y in levels, (1 - y) * slope Q t y) ∧
    sensor Y t - floorS d = 2 * (∫ y in Ico (z t) 1, (1 - y) * slope Q t y) ∧
    HasDerivAt (shift Q) (F (electric Y t) + 2 * ε * inverseSlope Q t 0) t ∧
    HasDerivAt (sensor Y) (B (z t) * F (electric Y t) + 2 * ε * inverseSlope Q t (z t)) t ∧
    ∀ y ∈ levels, Q t (-y) = -Q t y ∧ 0 < slope Q t y ∧
      HasDerivAt (fun a => Q a y)
        (y * F (electric Y t) - ε * deriv (inverseSlope Q t) y) t ∧
      HasDerivAt (fun a => centered Q a y)
        (ε * (-deriv (deriv (inverseSlope Q t)) y - 2 * inverseSlope Q t 0)) t

/-- Recover the inverse equations from a compact complete rigid trajectory. -/
def InverseGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∀ Y : ℝ → X d,
    IsCompact (closure (range Y)) → CompleteIn ε η (closure (range Y)) Y →
    ∃ Q z, InverseFlow ε Y Q z

/-- U₁ in the stretched coordinate and diffusion time of §4.4. -/
def rescaled (ε : ℝ) (Q : Positions) (τ ξ : ℝ) :=
  B (Real.tanh ξ) * centered Q (τ / ε) (Real.tanh ξ)

/-- Uniform estimates for complete alternating solutions. The lower bound
on Bv is needed even when d is zero. -/
def SpatialGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window,
    ∃ k K : ℝ, ∃ C : ℕ → ℝ, 0 < k ∧ 0 < K ∧ (∀ n, 0 < C n) ∧
      Small fun ε η => ∀ Y : ℝ → X d, Alternating W ε η Y →
        ∀ Q z, InverseFlow ε Y Q z →
          (∀ t : ℝ, k ≤ B (z t) ∧ ∀ y ∈ levels,
            k ≤ B y * slope Q t y ∧ B y * slope Q t y ≤ K) ∧
          (∀ (n : ℕ) (τ ξ : ℝ), |iteratedDeriv n (rescaled ε Q τ) ξ| +
            |iteratedDeriv n (fun x => deriv (fun a => rescaled ε Q a x) τ) ξ| ≤ C n)

/-- A sample allows a different arbitrary physical time origin at each parameter pair. -/
structure Sample (d : ℝ) where
  ε : ℕ → ℝ
  η : ℕ → ℝ
  origin : ℕ → ℝ
  Y : ℕ → ℝ → X d
  Q : ℕ → Positions
  z : ℕ → ℝ → ℝ

/-- Genuine parameter sequence on full alternating trajectories. -/
def Sample.Legal (A : Sample d) (W : Window) : Prop :=
  Approach A.ε A.η ∧ ∀ i, Alternating W (A.ε i) (A.η i) (A.Y i) ∧
    InverseFlow (A.ε i) (A.Y i) (A.Q i) (A.z i)

/-- Reindexing all fields together. -/
def Sample.along (A : Sample d) (i : ℕ → ℕ) : Sample d :=
  ⟨A.ε ∘ i, A.η ∘ i, A.origin ∘ i, A.Y ∘ i, A.Q ∘ i, A.z ∘ i⟩

/-- Even extension of the measured anchored potential in (5.1). -/
def Sample.M (A : Sample d) (i : ℕ) (τ y : ℝ) :=
  potential (A.Q i (A.origin i + τ / A.ε i)) |y|

end PeriodicFronts.Plan
