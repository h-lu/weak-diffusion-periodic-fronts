module
public import Statement

/-!
# Open proof obligations for §2

Each name ending in `Goal` denotes an unproved proposition. None of these
propositions is an assumption of a principal statement. This file fixes possible
handoffs between the Cauchy theory, scalar comparison and compactness.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- A rectangle for this predicate, with independent positive coordinates. -/
def Small (P : ℝ → ℝ → Prop) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε η : ℝ, InBox a b ε η → P ε η

/-- For errors that are nonnegative in a sufficiently small rectangle. -/
def Vanishes (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Small fun ε η => 0 ≤ r ε η ∧ r ε η < δ

/-- Independent positive sequences. No rate or monotonicity is assumed. -/
def Approach (ε η : ℕ → ℝ) : Prop :=
  (∀ i, 0 < ε i ∧ 0 < η i) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0)

/-- (2.4) on a single state, using an actual twice continuously differentiable version. -/
def Rigid (x : X d) : Prop :=
  ∃ n : ℝ → ℝ, n =ᵐ[volume] density (base x) ∧ ContDiff ℝ 2 n ∧
    (∀ z : ℝ, n (d - z) = 1 - n (d + z)) ∧
    (∀ z : ℝ, 0 < deriv n z) ∧ ∀ z : ℝ, 0 < z → deriv (deriv n) (d + z) ≤ 0

/-- The heat equation with a given continuous field. No feedback equation is imposed.
Both the input and all subsequent states carry this same prescribed field history. -/
def Prescribed (ε : ℝ) (E : ℝ → ℝ) (Y : ℝ → D d) : Prop :=
  ContinuousOn Y (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), field (Y t) = E t) ∧
  ∀ t : ℝ, 0 < t → ∀ᵐ x : ℝ,
    Integrable (initialTerm ε t x (Y 0)) ∧
    (∀ r ∈ Ioo 0 t, Integrable (sourceTerm ε (t - r) x (Y r))) ∧
    IntegrableOn (source ε t x Y) (Ioo 0 t) ∧
    density (Y t) x - ref x = (∫ y, initialTerm ε t x (Y 0) y) +
      ∫ r in Ioo 0 t, source ε t x Y r

/-- Scalar comparison in (2.3), including the strict form at equal mass. The
distance between the two paths equals their L¹ difference, as the fields agree. -/
def ComparisonGoal : Prop :=
  ∀ d ε : ℝ, 0 < ε → ∀ E : ℝ → ℝ, ContinuousOn E (Ici 0) →
    (∃ Y : ℝ → D d, Prescribed ε E Y ∧
      density (Y 0) =ᵐ[volume] (fun z => ref (z - d)) ∧
      ∀ t : ℝ, 0 < t → ∃ x : X d, base x = Y t ∧ Rigid x) ∧
    ∀ Y Z : ℝ → D d, Prescribed ε E Y → Prescribed ε E Z →
      ∀ a b : ℝ, 0 ≤ a → a < b →
        dist (Y b) (Z b) ≤ dist (Y a) (Z a) ∧
        (Y a ≠ Z a → dist (Y b) (Z b) < dist (Y a) (Z a))

/-- (2.9)–(2.10) for the comparison path. Its time-zero value is also rigid. -/
def CompressionGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d ε : ℝ, 0 < ε →
    ∀ E : ℝ → ℝ, ∀ Y : ℝ → D d, Prescribed ε E Y →
      (∀ t ∈ Ici (0 : ℝ), ∃ x : X d, base x = Y t ∧ Rigid x) →
      ∀ a b : ℝ, 0 ≤ a → a < b →
        (∀ K : ℝ, 0 ≤ K → (∀ t ∈ Icc a b, F (E t) ≤ K) →
          observe (Y b) - observe (Y a) ≤ 2 * K * (b - a) + C * Real.sqrt (ε * (b - a))) ∧
        (∀ k : ℝ, 0 < k → (∀ t ∈ Icc a b, F (E t) ≤ -k) →
          observe (Y b) - observe (Y a) ≤ 4 * ε * Real.log 2 / k)

/-- Observation of a regular path. -/
def sensor (Y : ℝ → X d) (t : ℝ) := observe (base (Y t))

/-- Positive-time maximum principle and the physical flux identity (2.1). -/
def InteriorFlux (ε : ℝ) (Y : ℝ → X d) : Prop :=
  ∃ n, ClassicalDensity ε (Ioi 0) Y n ∧ ∀ t : ℝ, 0 < t →
    (∀ x : ℝ, 0 < n t x ∧ n t x < 1) ∧ floorS d < sensor Y t ∧
    HasDerivAt (sensor Y)
      (4 * F (electric Y t) * n t 0 * (1 - n t 0) + 4 * ε * deriv (n t) 0) t

/-- Cauchy theory with smoothing, restarting and compatibility on complete paths.
For a rough trace only positive-time values of the X trajectory are used. -/
def Flow (ε η : ℝ) (U : Evolution d) : Prop :=
  WellPosed ε η U ∧ (∀ q, InteriorFlux ε (U q)) ∧
  (∀ t : ℝ, 0 < t → Continuous fun q => U q t) ∧
  (∀ q, ∀ t a : ℝ, 0 < t → 0 ≤ a → U (base (U q t)) a = U q (t + a)) ∧
  ∀ Y : ℝ → X d, ClassicalOn ε η univ Y →
    ∀ t a : ℝ, 0 ≤ a → U (base (Y t)) a = Y (t + a)

/-- §2.1 and the continuation part of Lemma 2.1. -/
def CauchyGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∃ U : Evolution d, Flow ε η U

/-- The forward limit set in the strong X metric. -/
def omega (U : Evolution d) (q : D d) : Set (X d) :=
  {x | ∀ a : ℝ, 0 < a → x ∈ closure (U q '' Ici a)}

/-- All-time physical trajectory in a specified set. -/
def CompleteIn (ε η : ℝ) (K : Set (X d)) (Y : ℝ → X d) : Prop :=
  ClassicalOn ε η univ Y ∧ ∀ t, Y t ∈ K ∧ Rigid (Y t)

/-- Compactness and rigidity concern limit sets only. -/
def Reduced (ε η : ℝ) (U : Evolution d) : Prop :=
  ∀ q : D d, IsCompact (closure (U q '' Ici 1)) ∧
    IsCompact (omega U q) ∧ IsConnected (omega U q) ∧
    ∀ x ∈ omega U q, ∃ Y : ℝ → X d, CompleteIn ε η (omega U q) Y ∧ Y 0 = x

/-- Tightness, compactness and asymptotic symmetry in Lemma 2.1. -/
def CompactnessGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∀ U : Evolution d, Flow ε η U → Reduced ε η U

/-- The limit-set arguments need both the forward flow and its compact reduction. -/
def Dynamics (ε η : ℝ) (U : Evolution d) : Prop := Flow ε η U ∧ Reduced ε η U

/-- Metric consequences used when passing from complete trajectories to arbitrary
physical data. Includes the exact limit set of each periodic solution. -/
def OmegaGoal : Prop :=
  ∀ d ε η : ℝ, 0 < ε → 0 < η → ∀ U : Evolution d, Dynamics ε η U →
    (∀ q : D d, ∀ x : X d, omega U q = {x} → Tendsto (U q) atTop (𝓝 x)) ∧
    (∀ Φ : ℝ → X d, RegularPeriodic ε η Φ → omega U (base (Φ 0)) = range Φ) ∧
    ∀ q : D d, ∀ Φ : ℝ → X d, RegularPeriodic ε η Φ →
      (omega U q ∩ range Φ).Nonempty →
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun i => distZero (U q (t i)) Φ) atTop (𝓝 0)

end PeriodicFronts.Plan
