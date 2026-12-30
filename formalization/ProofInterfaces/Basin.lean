module
public import ProofInterfaces.Linear

/-!
# Obstructions to a basin of attraction for the middle equilibrium

The codimension-two cone is specified in the signed space of variations.
Density and category are relative to the two constrained physical spaces.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- The interior class used to differentiate within physical data. -/
def InteriorDatum (x : X d) : Prop :=
  ∃ n : ℝ → ℝ, n =ᵐ[volume] density (base x) ∧ ContDiff ℝ ∞ n ∧
    (∀ z, 0 < n z ∧ n z < 1) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ z : ℝ, |n z - step z| + |iteratedDeriv (j+1) n z| ≤ C * Real.exp (-a * |z-d|)

/-- Completeness on the closed slices and density of the allowed base points. -/
def BaireGoal : Prop :=
  ∀ d : ℝ, CompleteSpace (D d) ∧ CompleteSpace (X d) ∧
    Dense {x : X d | InteriorDatum x} ∧ Dense (base '' {x : X d | InteriorDatum x})

/-- Small variations of both signs along a smooth zero-mass direction, with an
arbitrary real field component. The path outside the indicated interval is irrelevant. -/
def Allowed (x : X d) (a : ℝ → X d) : Prop :=
  a 0 = x ∧ ContinuousAt a 0 ∧
  ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∫ z, h z) = 0 ∧
    ∃ e : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), field (base (a r)) = field (base x) + r * e ∧
      deltaN (a r) x =ᵐ[volume] (fun z => r * h z)

/-- Lemma 10.2 in signed L¹ + H² and field coordinates. -/
def DenseRangeGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∀ U : Evolution d, Flow ε η U →
    ∀ x : X d, InteriorDatum x → ∀ t : ℝ, 0 < t →
      ∀ v, Tangent d 0 v → ∀ δ : ℝ, 0 < δ →
        ∃ a : ℝ → X d, Allowed x a ∧ ∃ w : Variation, Tangent d 0 w ∧ dist w v < δ ∧
          HasDerivAt (fun r => coords (U (base (a r)) t)) w 0

/-- Confinement at integer times only. -/
def trapped (U : Evolution d) (e : X d) (δ : ℝ) (N : ℕ) : Set (D d) :=
  {q | ∀ j : ℕ, N ≤ j → dist (U q j) e ≤ δ}

/-- Cone consequence of the Lipschitz graph in Proposition 10.1. The bounded
projection splits off a two-dimensional space of genuine zero-mass directions. -/
def Cone (U : Evolution d) (e : X d) (δ : ℝ) : Prop :=
  ∃ π : Variation →L[ℝ] (Fin 2 → ℝ), ∃ J : (Fin 2 → ℝ) →L[ℝ] Variation,
    (∀ u, Tangent d 0 (J u) ∧ π (J u) = u) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X d,
      base x ∈ trapped U e δ 0 → base y ∈ trapped U e δ 0 →
      let w := coords x - coords y
      ‖π w‖ ≤ C * ‖w - J (π w)‖

def ConeGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → Small fun ε η =>
    ∀ U : Evolution d, Dynamics ε η U → ∀ e ∈ equilibria d ε η,
      ∃ δ : ℝ, 0 < δ ∧ Cone U e δ

/-- The closed cone is incompatible with a relatively open set of trapped points.
N starts at one because rough traces do not have an X coordinate. -/
def PullbackGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∀ U : Evolution d, Dynamics ε η U →
    ∀ e ∈ equilibria d ε η, ∀ δ : ℝ, 0 < δ → Cone U e δ →
      ∀ N : ℕ, 1 ≤ N → let K := trapped U e δ N
        IsClosed K ∧ interior K = ∅ ∧ IsClosed (base ⁻¹' K) ∧ interior (base ⁻¹' K) = ∅

end PeriodicFronts.Plan
