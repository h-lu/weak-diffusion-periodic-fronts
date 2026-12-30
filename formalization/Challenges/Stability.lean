module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Theorem 1.3 of Haibo Lu, *Mass thresholds and periodic fronts in a viscous
conservation law with relaxation feedback*

Frozen article 6eedca5, Definition 1.1. All integrals are Lebesgue integrals.
Standalone statement for independent reading. The final proof is intentionally open.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped ContDiff Topology
set_option autoImplicit false

/-! ## Equations (1.1)–(1.4) and Definition 1.1 -/
/-- Transport coefficient, including the sign in front of the flux derivative. -/
def F (E : ℝ) : ℝ := 7 * E
/-- Feedback rate. The numerator and denominator of the printed fraction are 1 and 5. -/
def beta : ℝ := 1 / 5
/-- Cubic field law with the exact offset 0.06. -/
def R (E : ℝ) : ℝ := 29 / 10 + 3 * (E + 3 / 50) - 10 * (E + 3 / 50) ^ 3
/-- Left critical field. -/
def eL : ℝ := -(3 / 50) - 1 / Real.sqrt 10
/-- Lower observation fold. -/
def sLow : ℝ := R eL

/-- Minimum possible observation at this mass, including zero for every d ≥ 0. -/
def floorS (d : ℝ) : ℝ := 4 * max (-d) 0
/-- Indicator of the positive half-line. -/
def step (x : ℝ) : ℝ := if 0 < x then 1 else 0
/-- Fixed smooth reference N, independent of d. -/
def ref (x : ℝ) : ℝ := (1 + Real.tanh x) / 2
/-- Real L¹ of the whole line, modulo Lebesgue almost-everywhere equality. -/
abbrev L1 := Lp ℝ 1 (volume : Measure ℝ)
/-- Real L² of the whole line with the same quotient convention. -/
abbrev L2 := Lp ℝ 2 (volume : Measure ℝ)
/-- The stored pair is (n − H₀, E). The ambient metric is the sum metric. -/
abbrev Ambient := WithLp 1 (L1 × ℝ)
/-- All physical data in Definition 1.1. Neither symmetry nor monotonicity is required. -/
abbrev D (d : ℝ) := {q : Ambient //
  (∀ᵐ x : ℝ, step x + q.fst x ∈ Icc (0 : ℝ) 1) ∧ (∫ x, q.fst x) = -d}

variable {d : ℝ}
/-- A measurable representative, used only under integrals or up to a.e. equality. -/
def density (q : D d) (x : ℝ) : ℝ := step x + q.val.fst x
/-- Scalar field component. -/
def field (q : D d) : ℝ := q.val.snd
/-- Exact half-line observation in (1.1). -/
def observe (q : D d) : ℝ := 4 * ∫ x in Iio (0 : ℝ), density q x
/-- Distributional derivative on ℝ, tested against every real compactly supported smooth φ. -/
def WeakDx (u v : L2) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x * v x) = -(∫ x, deriv φ x * u x)
/-- The three entries in the H² norm with Euclidean summation. -/
abbrev Jet := WithLp 2 (L2 × WithLp 2 (L2 × L2))
/-- H² membership of n − N, recording the function and both weak derivatives in L². -/
def SobolevGraph (q : D d) (J : Jet) : Prop :=
  (J.fst : ℝ → ℝ) =ᵐ[volume] (fun x => density q x - ref x) ∧
  WeakDx J.fst J.snd.fst ∧ WeakDx J.snd.fst J.snd.snd
/-- The regular space, with the D metric plus H² distance. The weak jet is unique. -/
abbrev X (d : ℝ) := {p : WithLp 1 (D d × Jet) // SobolevGraph p.fst p.snd}
/-- Inclusion of the regular space into the physical data. -/
def base (x : X d) : D d := x.val.fst

/-- Sobolev coordinates relative to N. -/
def jet (x : X d) : Jet := x.val.snd
/-- Unweighted Sobolev and field distance with the L¹ term omitted. -/
def hDist (x y : X d) : ℝ := dist (jet x) (jet y) + |field (base x) - field (base y)|
/-- Density component of an actual difference of states, valid a.e. -/
def deltaN (x y : X d) (z : ℝ) : ℝ := density (base x) z - density (base y) z

/-! ## Whole-line Cauchy problem, §2.1 -/
/-- The heat kernel of ε ∂ₓₓ at positive lag a. -/
def kernel (ε a z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (4 * ε * a)) / Real.sqrt (4 * Real.pi * ε * a)
/-- Spatial derivative with respect to the output variable, evaluated at z = x − y. -/
def kernelX (ε a z : ℝ) : ℝ := -(z / (2 * ε * a)) * kernel ε a z
/-- Initial heat evolution of n − N, before integration in y. -/
def initialTerm (ε t x : ℝ) (q : D d) (y : ℝ) : ℝ :=
  kernel ε t (x - y) * (density q y - ref y)
/-- The divergence term and the additional reference source ε N″ in the equation for n − N. -/
def sourceTerm (ε a x : ℝ) (q : D d) (y : ℝ) : ℝ :=
  kernelX ε a (x - y) * (F (field q) * (density q y * (1 - density q y))) +
  kernel ε a (x - y) * (ε * deriv (deriv ref) y)
/-- Integral over the line at the earlier time r. Only r strictly between 0 and t is used. -/
def source (ε t x : ℝ) (Y : ℝ → D d) (r : ℝ) : ℝ :=
  ∫ y, sourceTerm ε (t - r) x (Y r) y
/-- Scalar integrand for the feedback, before division by η. -/
def feedback (q : D d) : ℝ := beta * (R (field q) - observe q)

/-- Mild solution on the closed forward half-line. The two integral equations use the
same path. The density equation holds in spatial a.e. classes at each positive time.
There is no regularity or tail limit imposed at time zero beyond membership in D. -/
def Mild (ε η : ℝ) (q : D d) (Y : ℝ → D d) : Prop :=
  Y 0 = q ∧ ContinuousOn Y (Ici 0) ∧
  ∀ t : ℝ, 0 < t →
    IntegrableOn (fun r => feedback (Y r)) (Ioo 0 t) ∧
    η * (field (Y t) - field q) = (∫ r in Ioo 0 t, feedback (Y r)) ∧
    ∀ᵐ x : ℝ, Integrable (initialTerm ε t x q) ∧
      (∀ r ∈ Ioo 0 t, Integrable (sourceTerm ε (t - r) x (Y r))) ∧
      IntegrableOn (source ε t x Y) (Ioo 0 t) ∧
      density (Y t) x - ref x = (∫ y, initialTerm ε t x q y) +
        ∫ r in Ioo 0 t, source ε t x Y r
/-- Field of a regular path. -/
def electric (Y : ℝ → X d) (t : ℝ) : ℝ := field (base (Y t))

/-- Classical density equation on an open time domain I, with a single representative
on the strip. The spatial derivative in the flux is expanded by the chain rule. -/
def ClassicalDensity (ε : ℝ) (I : Set ℝ) (Y : ℝ → X d) (n : ℝ → ℝ → ℝ) : Prop :=
  let dx := fun t => deriv (n t)
  let dxx := fun t => deriv (dx t)
  let rhs := fun t x => F (electric Y t) * ((1 - 2 * n t x) * dx t x) + ε * dxx t x
  let strip := I ×ˢ (univ : Set ℝ)
  ContinuousOn (Function.uncurry n) strip ∧ ContinuousOn (Function.uncurry dx) strip ∧
  ContinuousOn (Function.uncurry dxx) strip ∧ ContinuousOn (Function.uncurry rhs) strip ∧
  ∀ t ∈ I, n t =ᵐ[volume] density (base (Y t)) ∧ ContDiff ℝ 2 (n t) ∧
    Tendsto (n t) atBot (𝓝 0) ∧ Tendsto (n t) atTop (𝓝 1) ∧
    ∀ x : ℝ, n t x ∈ Icc (0 : ℝ) 1 ∧ HasDerivAt (fun r => n r x) (rhs t x) t
/-- Classical coupled solution, continuous in X. I is either (0,∞) or ℝ. -/
def ClassicalOn (ε η : ℝ) (I : Set ℝ) (Y : ℝ → X d) : Prop :=
  ContinuousOn Y I ∧ ContinuousOn (deriv (electric Y)) I ∧
  (∀ t ∈ I, HasDerivAt (electric Y) (feedback (base (Y t)) / η) t) ∧
  ∃ n, ClassicalDensity ε I Y n
/-- Physical path including the actual possibly rough trace q. Values before zero are unused. -/
def fromTrace (q : D d) (Y : ℝ → X d) (t : ℝ) : D d :=
  if t = 0 then q else base (Y t)

/-- Positive-time X trajectory with the right trace in D. For X data it starts
at the datum itself and is also X-continuous at zero. -/
def Solves (ε η : ℝ) (q : D d) (Y : ℝ → X d) : Prop :=
  Mild ε η q (fromTrace q Y) ∧ ClassicalOn ε η (Ioi 0) Y ∧
  ∀ x : X d, base x = q → Y 0 = x ∧ ContinuousOn Y (Ici 0)
/-- Candidate solution operator. Its laws are required in the conclusions below. -/
abbrev Evolution (d : ℝ) := D d → ℝ → X d

/-- For all physical initial states, a global solution and uniqueness against every
D-continuous mild competitor, even one with no classical regularity supplied. -/
def WellPosed (ε η : ℝ) (U : Evolution d) : Prop :=
  ∀ q : D d, Solves ε η q (U q) ∧
    ∀ Y : ℝ → D d, Mild ε η q Y → EqOn Y (fromTrace q (U q)) (Ici 0)

/-! ## Periodic trajectories and the phase convention -/
/-- A classical solution on all real times, periodic in X. -/
def RegularPeriodic (ε η : ℝ) (Φ : ℝ → X d) : Prop :=
  ClassicalOn ε η univ Φ ∧ ∃ T : ℝ, 0 < T ∧ Function.Periodic Φ T
/-- The nonconstant regular trajectories counted by the theorems. -/
def Orbit (ε η : ℝ) (Φ : ℝ → X d) : Prop :=
  RegularPeriodic ε η Φ ∧ ∃ t u : ℝ, Φ t ≠ Φ u
/-- Equivalence by a real time translation on the full state, with no spatial shift. -/
def SameOrbit (Φ Ψ : ℝ → X d) : Prop :=
  ∃ θ : ℝ, ∀ t : ℝ, Ψ t = Φ (t + θ)
/-- One representative and no other time-translation class. -/
def UniqueOrbit (ε η : ℝ) (Φ : ℝ → X d) : Prop :=
  Orbit ε η Φ ∧ ∀ Ψ : ℝ → X d, Orbit ε η Ψ → SameOrbit Φ Ψ
/-- Least strictly positive period of the full solution. -/
def LeastPeriod (Φ : ℝ → X d) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic Φ T ∧ ∀ u : ℝ, 0 < u → Function.Periodic Φ u → T ≤ u
/-- Distance in the X metric (weight [0]) to all phases of the orbit. -/
def distZero (x : X d) (Φ : ℝ → X d) : ℝ := ⨅ θ : ℝ, dist x (Φ θ)
/-- Independent positive parameter rectangle (1.5). -/
def InBox (εd ηd ε η : ℝ) : Prop := 0 < ε ∧ ε < εd ∧ 0 < η ∧ η < ηd

/-! ## Stability in physical space, (1.6)–(1.8) -/

open scoped ENNReal
/-- Distance in H² × ℝ, minimized independently over all time shifts. -/
def distH (x : X d) (Φ : ℝ → X d) : ℝ := ⨅ θ : ℝ, hDist x (Φ θ)

/-- The norm in (1.6) of x − y for the nonnegative weights used here.
An infinite weighted L¹ integral gives infinity, never a zero tail. -/
def weighted (W : ℝ → ℝ) (x y : X d) : ℝ≥0∞ :=
  ENNReal.ofReal (hDist x y) + ∫⁻ z, ENNReal.ofReal (W z * |deltaN x y z|)
/-- Moment weight of any real order p ≥ 0, centered at d. -/
def moment (d p z : ℝ) : ℝ := (1 + |z - d|) ^ p
/-- Weight used for both input and output in the exponential phase estimate. -/
def exponential (d ν z : ℝ) : ℝ := Real.exp (ν * |z - d|)
/-- Tail integrand in (1.7). Only the original density perturbation enters here. -/
def tail (ν rate t : ℝ) (x y : X d) (z : ℝ) : ℝ :=
  min 1 (Real.exp (ν * |z - d| - rate * t)) * |deltaN x y z|
/-- The complete envelope L(t;H) for H = x − y, including its Sobolev and field term. -/
def envelope (ν rate t : ℝ) (x y : X d) : ℝ :=
  Real.exp (-rate * t) * hDist x y + ∫ z, tail ν rate t x y z
/-- Convergence to a single fixed time translate in the full [0] norm. -/
def PhaseLimit (Y Φ : ℝ → X d) (θ : ℝ) : Prop :=
  Tendsto (fun t => dist (Y t) (Φ (t + θ))) atTop (𝓝 0)

/-- The envelope and the finite first moment phase assertion. Here x is precisely
Φ(θ₀) + H, so x in X quantifies all admissible joint perturbations. -/
def LocalBounds (U : Evolution d) (Φ : ℝ → X d) (C ν rate δ₀ : ℝ) : Prop :=
  ∀ θ₀ : ℝ, ∀ x : X d, dist x (Φ θ₀) ≤ δ₀ →
    (∀ t : ℝ, 0 ≤ t → distZero (U (base x) t) Φ ≤ C * envelope ν rate t x (Φ θ₀)) ∧
    (weighted (moment d 1) x (Φ θ₀) < ⊤ → ∃ θ : ℝ, PhaseLimit (U (base x)) Φ θ)

/-- Sufficiently small exponential perturbations converge in that same weight.
One phase works for convergence and for the estimate at every nonnegative time. -/
def WeightedPhase (U : Evolution d) (Φ : ℝ → X d) (C ν rate δw : ℝ) : Prop :=
  let W := exponential d ν
  ∀ θ₀ : ℝ, ∀ x : X d, weighted W x (Φ θ₀) ≤ ENNReal.ofReal δw →
    ∃ θ : ℝ, PhaseLimit (U (base x)) Φ θ ∧
      Tendsto (fun t => weighted W (U (base x) t) (Φ (t + θ))) atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → weighted W (U (base x) t) (Φ (t + θ)) ≤
        ENNReal.ofReal (C * Real.exp (-rate * t)) * weighted W x (Φ θ₀)

/-- Both polynomial estimates on L for each fixed finite-moment datum. No smallness
is needed for these bounds on the envelope itself. The last limit is L = o(t⁻ᵖ). -/
def MomentUpper (Φ : ℝ → X d) (ν rate p Cp : ℝ) : Prop :=
  ∀ θ₀ : ℝ, ∀ x : X d, weighted (moment d p) x (Φ θ₀) < ⊤ →
    (∀ t : ℝ, 0 ≤ t → envelope ν rate t x (Φ θ₀) ≤
      Cp * (1 + t) ^ (-p) * (weighted (moment d p) x (Φ θ₀)).toReal) ∧
    Tendsto (fun t => t ^ p * envelope ν rate t x (Φ θ₀)) atTop (𝓝 0)
/-- Values whose supremum appears in (1.8), at the specified phase zero. -/
def errorsAt (U : Evolution d) (Φ : ℝ → X d) (p δ t : ℝ) : Set ℝ :=
  {a | ∃ x : X d, weighted (moment d p) x (Φ 0) ≤ ENNReal.ofReal δ ∧
    a = distH (U (base x) t) Φ}

/-- Sharp uniform lower bound. The threshold time may depend on δ and p.
IsLUB expresses the actual supremum without assuming a maximizer. -/
def MomentLower (U : Evolution d) (Φ : ℝ → X d) (δ₀ p cp : ℝ) : Prop :=
  ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ∃ a : ℝ, IsLUB (errorsAt U Φ p δ t) a ∧ cp * δ * (1 + t) ^ (-p) ≤ a
/-- One perturbation per rate and radius violates every eventual big-O estimate. -/
def ArbitrarilySlow (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∀ σ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < σ t) → Tendsto σ atTop (𝓝 0) →
    ∀ ρ : ℝ, 0 < ρ → ∃ x : X d, 0 < dist x (Φ 0) ∧ dist x (Φ 0) < ρ ∧
      ∀ M : ℝ, 0 < M → ∀ t₀ : ℝ, 0 ≤ t₀ →
        ∃ t : ℝ, t₀ ≤ t ∧ M * σ t < distH (U (base x) t) Φ

/-- Lyapunov instability relative to X in H² × ℝ alone. A single exit radius
works for every initial radius, with both distances minimized over phase. -/
def UnstableH (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → ∃ x : X d, distH x Φ < δ ∧
    ∃ t : ℝ, 0 < t ∧ ρ ≤ distH (U (base x) t) Φ
/-- Joint constants for the estimates, followed by the separate sharpness assertions. -/
def StabilityClaims (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  (∃ C ν rate δ₀ δw : ℝ, 0 < C ∧ 0 < ν ∧ 0 < rate ∧ 0 < δ₀ ∧ 0 < δw ∧ δw ≤ δ₀ ∧
    LocalBounds U Φ C ν rate δ₀ ∧ WeightedPhase U Φ C ν rate δw ∧
    ∀ p : ℝ, 0 ≤ p → ∃ Cp cp : ℝ, 0 < Cp ∧ 0 < cp ∧
      MomentUpper Φ ν rate p Cp ∧ MomentLower U Φ δ₀ p cp) ∧
  ArbitrarilySlow U Φ ∧ UnstableH U Φ

/-- Theorem 1.3, with the existence of the flow and orbit required explicitly.
The rectangle can shrink relative to Theorem 1.2. Constants follow the parameters. -/
theorem theorem_1_3 :
  ∀ d : ℝ, floorS d < sLow → ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    ∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d, WellPosed ε η U ∧
      (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
      ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ := by
  sorry

end PeriodicFronts
