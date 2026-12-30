module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Mass thresholds and periodic fronts on the line

Statement vocabulary for Haibo Lu, *Mass thresholds and periodic fronts in a viscous
conservation law with relaxation feedback*, frozen edition 6eedca5. All integrals use
Lebesgue measure. The two principal propositions have no formal proofs at this stage.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped ContDiff Topology
set_option autoImplicit false

-- BEGIN coefficients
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

-- END coefficients

-- BEGIN countingLevels
/-- Right critical field. -/
def eR : ℝ := -(3 / 50) + 1 / Real.sqrt 10

/-- Upper observation fold. -/
def sHigh : ℝ := R eR

/-- Level at which transport vanishes on the critical graph. -/
def sZero : ℝ := R 0

-- END countingLevels

-- BEGIN model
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

-- END model

-- BEGIN differences
/-- Sobolev coordinates relative to N. -/
def jet (x : X d) : Jet := x.val.snd

/-- Unweighted Sobolev and field distance with the L¹ term omitted. -/
def hDist (x y : X d) : ℝ := dist (jet x) (jet y) + |field (base x) - field (base y)|

/-- Density component of an actual difference of states, valid a.e. -/
def deltaN (x y : X d) (z : ℝ) : ℝ := density (base x) z - density (base y) z
-- END differences

-- BEGIN evolution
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
-- END evolution

-- BEGIN periodic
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
-- END periodic

-- BEGIN dynamics
/-! ## Classification at fixed positive parameters -/

/-- Equilibria of the actual law, defined using the time-independent classical solution. -/
def equilibria (d ε η : ℝ) : Set (X d) :=
  {x | ClassicalOn ε η univ (fun _t => x)}

/-- The three columns of the table in Theorem 1.2. Extended cardinality rules out
infinite sets. A sole orbit means one class of all nonconstant regular solutions. -/
def Counts (d ε η : ℝ) : Prop :=
  let eqs := equilibria d ε η
  let nonePeriodic := ∀ Φ : ℝ → X d, ¬ Orbit ε η Φ
  (floorS d < sLow → eqs.encard = 1 ∧ ∃ Φ : ℝ → X d, UniqueOrbit ε η Φ) ∧
  (sLow ≤ floorS d → floorS d < sZero → eqs.encard = 3 ∧ nonePeriodic) ∧
  (sZero ≤ floorS d → eqs.encard = 1 ∧ nonePeriodic)

/-- Convergence to a single equilibrium or approach in distance to an actual orbit. -/
def Alternative (ε η : ℝ) (U : Evolution d) : Prop :=
  ∀ q : D d, (∃ x ∈ equilibria d ε η, Tendsto (U q) atTop (𝓝 x)) ∨
    ∃ Φ : ℝ → X d, Orbit ε η Φ ∧ Tendsto (fun t => distZero (U q t) Φ) atTop (𝓝 0)

/-- Basin defined by approach in X, including initial data that are only in D. -/
def basin (U : Evolution d) (Φ : ℝ → X d) : Set (D d) :=
  {q | Tendsto (fun t => distZero (U q t) Φ) atTop (𝓝 0)}

/-- Two relative topologies. Each uses its own metric, including on the preimage. -/
def BasinLarge (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  IsOpen (basin U Φ) ∧ Dense (basin U Φ) ∧
  IsOpen (base ⁻¹' basin U Φ) ∧ Dense (base ⁻¹' basin U Φ)

/-- Shape of the continuous representative of each periodic profile. -/
def FrontShape (Φ : ℝ → X d) : Prop :=
  ∀ t : ℝ, ∃ n : ℝ → ℝ, Continuous n ∧ n =ᵐ[volume] density (base (Φ t)) ∧
    StrictMono n ∧ ∀ x : ℝ, n (d - x) = 1 - n (d + x)

/-- A period from an upward crossing to the next, with one downward crossing inside.
The strict signs also exclude uncounted tangential zeros. -/
def Circuit (Φ : ℝ → X d) (T : ℝ) : Prop :=
  let E := electric Φ
  ∃ a b : ℝ, a < b ∧ b < a + T ∧
    E a = 0 ∧ 0 < deriv E a ∧ E b = 0 ∧ deriv E b < 0 ∧
    E (a + T) = 0 ∧ 0 < deriv E (a + T) ∧
    (∀ t ∈ Ioo a b, 0 < E t) ∧ (∀ t ∈ Ioo b (a + T), E t < 0)

/-- Claims on the orbit when it exists. Existence itself is part of Counts. -/
def OrbitProperties (ε η : ℝ) (U : Evolution d) : Prop :=
  ∀ Φ : ℝ → X d, Orbit ε η Φ →
    BasinLarge U Φ ∧ FrontShape Φ ∧ ∃ T : ℝ, LeastPeriod Φ T ∧ Circuit Φ T
-- END dynamics

-- BEGIN limit
/-! ## The fixed-mass limit of the least period, (8.25)

The limiting crossing is determined by the common stationary shape in §§2, 4 and 5.
The shape is compared with the actual inverse profiles, so the integral below
cannot be fitted by choosing an unrelated observation function.
-/

/-- Half of the centered density range in the coordinate y = 2n − 1. -/
def levels : Set ℝ := Ico 0 1

/-- Observation levels, including both folds. -/
def band : Set ℝ := Icc sLow sHigh

/-- Weight in the inverse equation (2.5). -/
def B (y : ℝ) : ℝ := 1 - y ^ 2

/-- The two outside solutions of R(E) = s. The inequalities select the correct
branches even at the double roots. -/
def Outer (minus plus : ℝ → ℝ) : Prop :=
  ContinuousOn minus band ∧ ContinuousOn plus band ∧
  ∀ s ∈ band, R (minus s) = s ∧ minus s ≤ eL ∧ R (plus s) = s ∧ eR ≤ plus s

/-- Reciprocal speed sum (4.3). -/
def speedSum (minus plus : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / |F (minus s)| + 1 / F (plus s)

/-- Inverse distance from d on the right half of a regular increasing profile. -/
def InverseAt (x : X d) (Q : ℝ → ℝ) : Prop :=
  IntegrableOn Q levels ∧ ∃ n : ℝ → ℝ,
    Continuous n ∧ n =ᵐ[volume] density (base x) ∧ StrictMono n ∧
    ∀ y ∈ levels, 0 ≤ Q y ∧ 2 * n (d + Q y) - 1 = y

/-- Anchored potential M₁ from (5.1), with r = 2 ∫ X. -/
def potential (Q : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 / B y * (∫ v in Ico y 1, Q v) - 2 * ∫ v in levels, Q v

/-- For a fixed shape u and shift r(s), integrate the inverse slope u + r(s). -/
def frozenInverse (u r : ℝ → ℝ) (s y : ℝ) : ℝ :=
  ∫ v in Ico 0 y, (u v + r s)

/-- Equations (2.5)–(2.8) and (5.3) in inverse-slope coordinates.
The crossing and the observed exterior mass determine the shift at every s. -/
def Frozen (d : ℝ) (u r z : ℝ → ℝ) : Prop :=
  ContinuousOn u levels ∧ MonotoneOn u levels ∧
  IntegrableOn (fun y => (1 - y) * u y) levels ∧ (∫ y in levels, (1 - y) * u y) = 0 ∧
  ContinuousOn r band ∧ ContinuousOn z band ∧
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ s ∈ band,
    (∀ y ∈ levels, k ≤ B y * (u y + r s) ∧ B y * (u y + r s) ≤ K) ∧
    IntegrableOn (frozenInverse u r s) levels ∧
    r s = 2 * (∫ y in levels, frozenInverse u r s y) ∧
    z s ∈ levels ∧ frozenInverse u r s (z s) = |d| ∧
    s - floorS d = 2 * (∫ y in Ico (z s) 1, (1 - y) * (u y + r s)) ∧
    HasDerivWithinAt r (1 / B (z s)) band s

/-- Stationarity in (5.4)–(5.5). The time average of Pₛ is a positive spatial constant.
Both integrals use the displaced observation speed. -/
def StationaryShape (u r z w : ℝ → ℝ) (L : ℝ) : Prop :=
  let travel := fun s => w s / B (z s)
  IntegrableOn travel band ∧ L = (∫ s in band, travel s) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ y ∈ levels,
    let term := fun s => travel s / (B y * (u y + r s))
    IntegrableOn term band ∧ (∫ s in band, term s) = c * L

/-- The common locally uniform potential limit of actual periodic profiles.
Time is arbitrary on the periodic solution. Only compact level intervals below 1 enter. -/
def LimitingPotential (d : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ b ∈ levels, ∀ δ : ℝ, 0 < δ →
    ∃ a h : ℝ, 0 < a ∧ 0 < h ∧ ∀ ε η : ℝ, InBox a h ε η →
      ∀ Φ : ℝ → X d, Orbit ε η Φ → ∀ t : ℝ, ∃ Q : ℝ → ℝ,
        InverseAt (Φ t) Q ∧ ∀ y ∈ Icc (0 : ℝ) b, |potential Q y - M y| < δ

/-- Formula (8.25). The low-level inverse represents the same anchored M₁ for all
shifts. In particular at d = 0 the crossing is zero and the integrand reduces to w. -/
def PeriodFormula (d L : ℝ) : Prop :=
  ∃ minus plus u r z : ℝ → ℝ, Outer minus plus ∧ Frozen d u r z ∧
    StationaryShape u r z (speedSum minus plus) L ∧
    LimitingPotential d (potential (frozenInverse u r sLow))

/-- A finite, strictly positive joint limit along the entire positive quadrant. -/
def PeriodLimit (d : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ PeriodFormula d L ∧
    ∀ δ : ℝ, 0 < δ → ∃ a h : ℝ, 0 < a ∧ 0 < h ∧
      ∀ ε η : ℝ, InBox a h ε η → ∀ Φ : ℝ → X d, Orbit ε η Φ →
        ∀ T : ℝ, LeastPeriod Φ T → |T - L| < δ
-- END limit

-- BEGIN classification
/-- Theorem 1.2. For each fixed mass the two upper bounds precede both independently
varying parameters and all data. The limit is required only in the existence regime. -/
def Classification : Prop :=
  ∀ d : ℝ, ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    (∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d,
      WellPosed ε η U ∧ Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U) ∧
    (floorS d < sLow → PeriodLimit d)
-- END classification

-- BEGIN stability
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
-- END stability

-- BEGIN stabilityTheorem
/-- Theorem 1.3, with the existence of the flow and orbit required explicitly.
The rectangle can shrink relative to Theorem 1.2. Constants follow the parameters. -/
def Stability : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    ∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d, WellPosed ε η U ∧
      (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
      ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ
-- END stabilityTheorem

end PeriodicFronts
