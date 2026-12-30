module
public import ProofInterfaces.Linear

/-!
# Signed attraction and physical tail estimates in §9.3

Absolute affine coordinates are used only in the signed extension. All claims
about the evolution U concern the actual physical solution. The compensated
density may take signed values.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
variable {d : ℝ}

/-- A signed extension of the same mass slice, based at an actual regular state.
Differences are measured by the ordinary sum norm of the ambient product. -/
def SignedSolution (ε η : ℝ) (x : X d) (Y : ℝ → Variation) : Prop :=
  let E := fun t => scalar (Y t)
  ContinuousOn Y (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), Tangent d 0 (Y t - coords x)) ∧
  ∃ n : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry n) (Ioi 0 ×ˢ univ) ∧
    ∀ t : ℝ, 0 < t →
      n t =ᵐ[volume] (fun z => step z + value (Y t) z) ∧
      IntegrableOn (n t) (Iio 0) ∧
      HasDerivAt E (beta / η * (R (E t) - 4 * ∫ z in Iio (0 : ℝ), n t z)) t ∧
      ∀ z, HasDerivAt (fun s => n s z)
        (ε * deriv (deriv (n t)) z + F (E t) * (1 - 2 * n t z) * deriv (n t) z) t

/-- Local exponential phase estimate on signed inputs with the same mass.
The witness is unique on nonnegative times among the signed competitors. -/
def SignedAttraction (ε η ν : ℝ) (Φ : ℝ → X d) : Prop :=
  ∃ C γ ρ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < ρ ∧
    ∀ θ : ℝ, ∀ v, Tangent d ν v → vSize d ν v ≤ ρ →
      ∃ Y : ℝ → Variation, Y 0 = coords (Φ θ) + v ∧ SignedSolution ε η (Φ θ) Y ∧
        (∀ Z, Z 0 = Y 0 → SignedSolution ε η (Φ θ) Z → EqOn Z Y (Ici 0)) ∧
        ∃ φ : ℝ, ∀ t ∈ Ici (0 : ℝ),
          let h := Y t - coords (Φ (t + φ))
          Tangent d ν h ∧ vSize d ν h ≤ C * Real.exp (-γ * t) * vSize d ν v

/-- Contraction of a power and summation of successive flight-time errors. -/
def SignedAttractionGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
      SignedAttraction ε η (edgeRate ε Φ T) Φ

/-- Smooth nonnegative compactly supported density of mass one. -/
def Bump (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1

/-- A signed density with its H² jet and zero field, without a mass restriction. -/
def Component (v : Variation) : Prop :=
  scalar v = 0 ∧ (v.snd.fst : ℝ → ℝ) =ᵐ[volume] value v ∧
  WeakDx v.snd.fst v.snd.snd.fst ∧ WeakDx v.snd.snd.fst v.snd.snd.snd

/-- The absorption equation with velocity determined by the actual solution
and its own exterior component. The initial perturbation can have either sign. -/
def Exterior (ε : ℝ) (Y : ℝ → X d) (y : X d) (k : ℝ → ℝ) (v : ℝ → Variation) : Prop :=
  ContinuousOn v (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), Component (v t)) ∧
  value (v 0) =ᵐ[volume] deltaN (Y 0) y ∧
  ∃ n h : ℝ → ℝ → ℝ, ClassicalDensity ε (Ioi 0) Y n ∧
    ContDiffOn ℝ ∞ (Function.uncurry h) (Ioi 0 ×ˢ univ) ∧
    ∀ t : ℝ, 0 < t → h t =ᵐ[volume] value (v t) ∧
      ∀ x : ℝ, let c := fun z => -F (electric Y t) * (1 - 2 * n t z + h t z)
        HasDerivAt (fun r => h r x) (ε * deriv (deriv (h t)) x -
          deriv (fun z => c z * h t z) x - k x * h t x) t

/-- Subtract v and return its signed integral in a fixed compact set. -/
def compensated (Y : ℝ → X d) (v : ℝ → Variation) (ζ : Variation) (t : ℝ) : Variation :=
  coords (Y t) - v t + (∫ z, value (v t) z) • ζ

/-- Bounds on the surviving exterior part, on each fixed-length time interval
of the compensated core and on a lift of its phase. -/
def CoreEstimate (Y Φ : ℝ → X d) (y : X d) (v : ℝ → Variation) (ζ : Variation)
    (C ν rate L : ℝ) : Prop :=
  let err := fun t => envelope ν rate t (Y 0) y
  (∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ C * err t) ∧
  ∃ θ : ℕ → ℝ, ∀ j : ℕ, let l := j * L
    |θ (j+1) - θ j - L| ≤ C * err l ∧
    ∀ a ∈ Icc (0 : ℝ) L, let h := compensated Y v ζ (l+a) - coords (Φ (θ j+a))
      Tangent d ν h ∧ vSize d ν h ≤ C * err l

/-- A common choice of weight, rates and small radii. The regularity and
smallness hypotheses in the second clause are those of the original physical input. -/
def PhysicalControl (ε : ℝ) (U : Evolution d) (Φ : ℝ → X d) (T : ℝ) : Prop :=
  let ν := edgeRate ε Φ T
  ∃ C rate L ρ ρw : ℝ, 0 < C ∧ 0 < ν ∧ 0 < rate ∧ 0 < L ∧ 0 < ρ ∧ 0 < ρw ∧ ρw ≤ ρ ∧
    WeightedPhase U Φ C ν rate ρw ∧
    ∃ k ψ : ℝ → ℝ, ∃ ζ : Variation,
      ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ z, 0 ≤ k z) ∧
      Bump ψ ∧ Component ζ ∧ value ζ =ᵐ[volume] ψ ∧
      ∀ θ : ℝ, ∀ x : X d, dist x (Φ θ) ≤ ρ →
        ∃ v, Exterior ε (U (base x)) (Φ θ) k v ∧
          CoreEstimate (U (base x)) Φ (Φ θ) v ζ C ν rate L

def CompensationGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ U : Evolution d, Dynamics ε η U → ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
      PhysicalControl ε U Φ T

/-- First-moment summability and polynomial bounds on the envelope for any
regular pair. Includes order zero and all nonintegral nonnegative orders. -/
def EnvelopeGoal : Prop :=
  ∀ d ν rate : ℝ, 0 < ν → 0 < rate →
    (∀ z : ℝ, (∫ t in Ici (0 : ℝ), min 1 (Real.exp (ν * |z-d| - rate * t))) =
      (1 + ν * |z-d|) / rate) ∧
    (∀ L : ℝ, 0 < L → ∀ x y : X d, weighted (moment d 1) x y < ⊤ →
      Summable fun j : ℕ => envelope ν rate (j * L) x y) ∧
    (∀ p : ℝ, 0 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ Φ : ℝ → X d, MomentUpper Φ ν rate p Cp)

end PeriodicFronts.Plan
