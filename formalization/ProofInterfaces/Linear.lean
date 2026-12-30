module
public import ProofInterfaces.Return

/-!
# Variations in the physical variables

The signed ambient space is only used for the proof interfaces. The principal
statements use the constrained spaces at all times. The section maps below are
defined by the PDE and by subtraction of the time tangent at the actual return.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- Linear ambient coordinates of a difference and its Sobolev jet. -/
abbrev Variation := WithLp 1 (Ambient × Jet)

/-- Affine coordinates of a regular datum. Only differences are tangent vectors. -/
def coords (x : X d) : Variation := WithLp.toLp 1 ((base x).val, jet x)

/-- Density component of a signed variation. -/
def value (v : Variation) (x : ℝ) := v.fst.fst x

/-- Field component. -/
def scalar (v : Variation) := v.fst.snd

/-- Signed differences in the space 𝒴_μ. No pointwise bounds on h. -/
def Tangent (d μ : ℝ) (v : Variation) : Prop :=
  (v.snd.fst : ℝ → ℝ) =ᵐ[volume] value v ∧
  WeakDx v.snd.fst v.snd.snd.fst ∧ WeakDx v.snd.snd.fst v.snd.snd.snd ∧
  (∫ x, value v x) = 0 ∧ Integrable (fun x => exponential d μ x * |value v x|)

def vSize (d μ : ℝ) (v : Variation) :=
  ‖v.snd‖ + |scalar v| + ∫ x, exponential d μ x * |value v x|

def Section (d μ : ℝ) (v : Variation) := Tangent d μ v ∧ scalar v = 0

/-- The actual exponential weight ν = χ/2. -/
def edgeRate (ε : ℝ) (Φ : ℝ → X d) (T : ℝ) :=
  (∫ t in Icc 0 T, -F (electric Φ t)) / (2 * ε * T)

/-- Both tails and derivative control of the periodic density from Lemma 9.1. -/
def TailProfile (ε ν k K : ℝ) (C : ℕ → ℝ) (Φ : ℝ → X d) : Prop :=
  ∃ n, ClassicalDensity ε univ Φ n ∧ ContDiff ℝ ∞ (Function.uncurry n) ∧
    ∀ t : ℝ, ∃ Q, InverseAt (Φ t) Q ∧
      (∀ ξ : ℝ, 0 ≤ ξ → |Q (Real.tanh ξ) - ξ / ν| ≤ K) ∧
      (∀ x : ℝ, 0 ≤ x →
        1 - n t (d + x) ∈ Icc (k * Real.exp (-2 * ν * x)) (K * Real.exp (-2 * ν * x)) ∧
        n t (d - x) ∈ Icc (k * Real.exp (-2 * ν * x)) (K * Real.exp (-2 * ν * x))) ∧
      (∀ x : ℝ, k * Real.exp (-2 * ν * |x-d|) ≤ deriv (n t) x) ∧
      ∀ (j : ℕ) (x : ℝ), |iteratedDeriv (j+1) (n t) x| +
        |iteratedDeriv j (fun y => deriv (fun a => n a y) t) x| ≤
          C j * Real.exp (-2 * ν * |x-d|)

def TailsGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, ∃ k K : ℝ, ∃ C : ℕ → ℝ,
    0 < k ∧ 0 < K ∧ (∀ j, 0 < C j) ∧ Small fun ε η =>
      ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
        let ν := edgeRate ε Φ T
        ν ∈ Icc k K ∧ TailProfile ε ν k K C Φ

/-- Uncorrected physical first variation (9.2) on one complete turn.
Clock time l starts at the left arrival a. Densities are represented a.e. at every
time. Differentiation is confined to the interior of the positive time interval. -/
def LinearPath (ε η ν : ℝ) (Φ : ℝ → X d) (n : ℝ → ℝ → ℝ)
    (a T : ℝ) (v : ℝ → Variation) : Prop :=
  let e := fun l => scalar (v l)
  (∀ l ∈ Icc (0 : ℝ) T, Tangent d ν (v l) ∧
    Tendsto (fun r => vSize d ν (v r - v l)) (𝓝[Icc 0 T] l) (𝓝 0)) ∧
  ∃ h : ℝ → ℝ → ℝ, (∀ l ∈ Icc (0 : ℝ) T, h l =ᵐ[volume] value (v l)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry h) (Ioo 0 T ×ˢ univ) ∧
    ∀ l ∈ Ioo (0 : ℝ) T,
      let V := fun x => -F (electric Φ (a+l)) * (1 - 2 * n (a+l) x)
      let flux := fun x => n (a+l) x * (1 - n (a+l) x)
      HasDerivAt e (beta / η * (deriv R (electric Φ (a+l)) * e l -
        4 * ∫ x in Iio (0 : ℝ), h l x)) l ∧
      ∀ x : ℝ, HasDerivAt (fun r => h r x)
        (ε * deriv (deriv (h l)) x - deriv (fun y => V y * h l y) x +
          7 * e l * deriv flux x) l

/-- First variation on E = j₋. The output has zero field component and its
density has the temporal tangent removed. The spatial translation is excluded
by the zero mass constraint. -/
def LinearStep (ε η ν : ℝ) (Φ : ℝ → X d) (a T : ℝ) (x y : Variation) : Prop :=
  Section d ν x ∧ Section d ν y ∧
  ∃ n, ClassicalDensity ε univ Φ n ∧ ∃ v, LinearPath ε η ν Φ n a T v ∧ v 0 = x ∧
    value y =ᵐ[volume] (fun z => value (v T) z -
      scalar (v T) / deriv (electric Φ) a * deriv (fun r => n r z) a)

/-- Left arrival of the one-turn periodic orbit, with the corresponding right hit. -/
def AtSection (W : Window) (ε η : ℝ) (Φ : ℝ → X d) (a T : ℝ) : Prop :=
  FirstReturn W ε η Φ T ∧ ∃ b, Turn W ε η Φ a b (a+T)

/-- Physical consequence needed from the past-variation part of Proposition 8.3
and the coordinate change in §9.2. The index counts turns back into the past.
This cut requires only the variations induced by the physical linear equation. -/
def PastSectionGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ Φ : ℝ → X d, ∀ a T, AtSection W ε η Φ a T →
      let ν := edgeRate ε Φ T
      ∀ v : ℕ → Variation,
        (∀ i, LinearStep ε η ν Φ a T (v (i+1)) (v i)) →
        (∀ i, ∀ᵐ z : ℝ, value (v i) (d-z) = -value (v i) (d+z)) →
        (∃ M : ℝ, ∀ i, vSize d ν (v i) ≤ M) → v 0 = 0

/-- A concrete power bound for the return derivative. Its action is uniquely
specified on every signed weighted section vector. -/
def ContractingPower (ε η ν : ℝ) (Φ : ℝ → X d) (a T : ℝ) : Prop :=
  ∃ P : Variation → Variation,
    (∀ x, Section d ν x → ∀ y, LinearStep ε η ν Φ a T x y ↔ y = P x) ∧
    ∃ k : ℕ, 0 < k ∧ ∀ x, Section d ν x → vSize d ν (P^[k] x) ≤ vSize d ν x / 2

/-- Consequence of Proposition 9.2 used by the nonlinear return argument. -/
def PowerGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ W : Window, Small fun ε η =>
    ∀ Φ : ℝ → X d, ∀ a T, AtSection W ε η Φ a T →
      ContractingPower ε η (edgeRate ε Φ T) Φ a T

end PeriodicFronts.Plan
