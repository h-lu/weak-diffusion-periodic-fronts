module
public import ProofInterfaces.Attraction

/-!
# Sharpness and Lyapunov instability in §9.4

Three different choices of physical data are required. The infinite sum chooses
one datum for an entire sequence of times. The broadening argument uses the
field minimum and compares to every phase simultaneously.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
variable {d : ℝ}

/-- Smooth packet shifted to the left, balanced by a fixed compact deficit. -/
def Packet (x y : X d) (ψ ζ : ℝ → ℝ) (m l : ℝ) : Prop :=
  field (base x) = field (base y) ∧
  deltaN x y =ᵐ[volume] (fun z => m * (ψ (z - d + l) - ζ z))

/-- Detect a deficit at a phase actually minimizing the Sobolev and field distance. -/
def Deficit (y : X d) (Φ : ℝ → X d) (K m : ℝ) : Prop :=
  ∃ θ : ℝ, hDist y (Φ θ) = distH y Φ ∧
    m / 2 ≤ |∫ z in Icc (d-K) (d+K), deltaN y (Φ θ) z|

/-- Uniform in small amplitude. The time at which the packet is to be seen
is chosen before the physical datum. -/
def SinglePacket (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∃ ψ ζ : ℝ → ℝ, Bump ψ ∧ Bump ζ ∧ Function.support ψ ⊆ Icc (-1 : ℝ) 1 ∧
    ∃ K C₁ t₀ m₀ : ℝ, 0 < K ∧ 0 < C₁ ∧ 0 ≤ t₀ ∧ 0 < m₀ ∧
      ∀ p : ℝ, 0 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
        ∀ t ∈ Ici t₀, ∀ m ∈ Ioc (0 : ℝ) m₀, let l := C₁ * (1+t)
          ∃ x : X d, Packet x (Φ 0) ψ ζ m l ∧
            weighted (moment d p) x (Φ 0) ≤ ENNReal.ofReal (Cp * m * (1+l) ^ p) ∧
            Deficit (U (base x) t) Φ K m

/-- The positive masses are indexed starting at zero, with total m. -/
def portion (m : ℝ) (i : ℕ) := m / 2 ^ (i+1)

/-- One infinite series, with disjoint positive packets and summable masses.
A lower bound linear in the current mass suffices against a quadratic rate. -/
def ManyPackets (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∀ σ : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), 0 < σ t) → Tendsto σ atTop (𝓝 0) →
    ∀ ρ : ℝ, 0 < ρ → ∃ x : X d, dist x (Φ 0) ∈ Ioo (0 : ℝ) ρ ∧
      field (base x) = field (base (Φ 0)) ∧
      ∃ ψ ζ : ℝ → ℝ, Bump ψ ∧ Bump ζ ∧ Function.support ψ ⊆ Icc (-1 : ℝ) 1 ∧
      ∃ m C₁ c : ℝ, 0 < m ∧ 0 < C₁ ∧ 0 < c ∧
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        (∀ i, 0 ≤ t i ∧ 2 < C₁ * (t (i+1) - t i) ∧ σ (t i) ≤ portion m i ^ 2) ∧
        (∀ᵐ z : ℝ, HasSum
          (fun i => portion m i * (ψ (z-d+C₁*(1+t i)) - ζ z)) (deltaN x (Φ 0) z)) ∧
        ∀ᶠ i in atTop, c * portion m i ≤ distH (U (base x) (t i)) Φ

/-- The pulse and the infinite sum use the actual nonlinear solution. -/
def PacketsGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ U : Evolution d, Dynamics ε η U → ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
      SinglePacket U Φ ∧ ManyPackets U Φ

/-- A small amount of a broad sigmoid at minimum field, centered at d. -/
def Broad (x y : X d) (a L : ℝ) : Prop :=
  field (base x) = field (base y) ∧
  density (base x) =ᵐ[volume] (fun z =>
    (1 - a / L) * density (base y) z + a / L * ref ((z-d) / L))

/-- A fixed time and gap below the entire orbit, despite convergence in H² × ℝ. -/
def BroadeningGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ U : Evolution d, Dynamics ε η U → ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
      ∃ θ a t b : ℝ, (∀ s : ℝ, electric Φ θ ≤ electric Φ s) ∧ 0 < a ∧ 0 < t ∧ 0 < b ∧
        ∃ x : ℝ → X d, Tendsto (fun L => hDist (x L) (Φ θ)) atTop (𝓝 0) ∧
          Tendsto (fun L => observe (base (x L))) atTop
            (𝓝 (sensor Φ θ + 4 * a * ∫ z in Iio (0 : ℝ), ref z)) ∧
          ∀ᶠ L in atTop, Broad (x L) (Φ θ) a L ∧
            electric (U (base (x L))) t ≤ electric Φ θ - b

end PeriodicFronts.Plan
