module
public import ProofInterfaces.Inverse

/-!
# Nonlinear and linear limiting equations in §5

The class of limiting shapes is defined by convergence of solutions of the
physical law. Stationarity and the absence of past solutions are separate goals.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

/-- Weight used for both the frozen average and its variation. -/
def Speed (w : ℝ → ℝ) : Prop :=
  (∃ m p : ℝ → ℝ, Outer m p ∧ w = speedSum m p) ∧
  ContinuousOn w band ∧ (∀ s ∈ band, 0 < w s) ∧ IntegrableOn (deriv w) band

/-- A shape records u and the two functions of the observation in (5.3). -/
structure Shape where
  u : ℝ → ℝ
  r : ℝ → ℝ
  z : ℝ → ℝ

/-- Even extension of M₁, independent of the chosen shift. -/
def Shape.M (f : Shape) (y : ℝ) : ℝ := potential (frozenInverse f.u f.r sLow) |y|

/-- j, the derivative of the displacement with respect to s. -/
def Shape.j (f : Shape) (s : ℝ) := 1 / B (f.z s)

/-- Pₛ(y) at frozen shape. -/
def Shape.P (f : Shape) (s y : ℝ) := 1 / (B y * (f.u y + f.r s))

/-- Physical duration of a frozen turn. -/
def Shape.travel (f : Shape) (w : ℝ → ℝ) := ∫ s in band, w s * f.j s

/-- Time average at a fixed level y, including the moving crossing factor. -/
def Shape.mean (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  (∫ s in band, w s * f.j s * f.P s y) / f.travel w

/-- The second moment A₁. -/
def Shape.second (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  (∫ s in band, w s * f.j s * (f.P s y) ^ 2) / f.travel w

/-- Spatial regularity and the inverse-position observation identity, including
the unique maximizing point at the center when d = 0. -/
def Shape.Valid (f : Shape) (d : ℝ) : Prop :=
  Frozen d f.u f.r f.z ∧ ContDiffOn ℝ ∞ f.M (Ioo (-1 : ℝ) 1) ∧
  (∀ s ∈ band, ∀ y ∈ levels,
    potential (frozenInverse f.u f.r s) y = f.M y ∧
    B y * (f.M y + f.r s) - 2 * (1 - y) * |d| ≤ s - floorS d ∧
    (B y * (f.M y + f.r s) - 2 * (1 - y) * |d| = s - floorS d ↔ y = f.z s))

/-- Local uniform convergence with every fixed spatial derivative on bounded
diffusion-time windows. -/
def Tracks (A : Sample d) (G : ℝ → Shape) : Prop :=
  ∀ k : ℕ, ∀ a : ℝ, 0 < a → ∀ b ∈ levels, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in atTop, ∀ τ ∈ Icc (-a) a, ∀ y ∈ Icc (0 : ℝ) b,
      |iteratedDeriv k (A.M i τ) y - iteratedDeriv k (G τ).M y| < δ

/-- The limiting shape is independently constrained by the PDE and by (5.3).
No limiting evolution or stationarity is included in this definition. -/
def Occurs (d : ℝ) (G : ℝ → Shape) : Prop :=
  (∀ τ, (G τ).Valid d) ∧ ∃ W : Window, ∃ A : Sample d, A.Legal W ∧ Tracks A G

/-- Equation (5.5) at every level, for all positive and negative diffusion times. -/
def Averaged (w : ℝ → ℝ) (G : ℝ → Shape) : Prop :=
  ∀ τ : ℝ, 0 < (G τ).travel w ∧
    IntegrableOn (fun s => w s * (G τ).j s) band ∧ ∀ y ∈ levels,
    IntegrableOn (fun s => w s * (G τ).j s * (G τ).P s y) band ∧
    HasDerivAt (fun t => (G t).M y) (2 * ((G τ).mean w y - (G τ).mean w 0)) τ

/-- Physical estimates on a turn starting at the sampled arrival. This cut
is independent of uniqueness and of any assertion of periodicity. -/
def TurnGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ w, Speed w →
    ∀ W : Window, ∀ A : Sample d, A.Legal W →
    ∀ G : ℝ → Shape, (∀ τ, (G τ).Valid d) → Tracks A G →
    ∀ b c : ℕ → ℝ, (∀ i, Turn W (A.ε i) (A.η i) (A.Y i) (A.origin i) (b i) (c i)) →
      Tendsto (fun i => c i - A.origin i) atTop (𝓝 ((G 0).travel w)) ∧
      ∀ y ∈ levels,
        Tendsto (fun i => ∫ t in Icc (A.origin i) (c i), inverseSlope (A.Q i) t y / B y)
          atTop (𝓝 ((G 0).travel w * (G 0).mean w y))

/-- Lemma 5.1. The second clause ensures the equation for every realized
limit, including any independently specified convergent subsequence. -/
def AveragingGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow →
    (∀ W : Window, ∀ A : Sample d, A.Legal W → ∃ i : ℕ → ℕ, StrictMono i ∧
      ∃ G : ℝ → Shape, (∀ τ, (G τ).Valid d) ∧ Tracks (A.along i) G) ∧
    ∀ w, Speed w → ∀ G, Occurs d G → Averaged w G

/-- A stationary limit obtained from actual first returns, with its pressure identity. -/
def Anchor (d : ℝ) (w : ℝ → ℝ) (f : Shape) : Prop :=
  Occurs d (fun _ => f) ∧ 0 < f.travel w ∧ StationaryShape f.u f.r f.z w (f.travel w)

/-- Existence of a stationary limit in the paragraph after Lemma 5.1. -/
def AnchorGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → ∀ w, Speed w → ∃ f, Anchor d w f

/-- Uniqueness includes the actual crossing and the shift functions. -/
def SameShape (f g : Shape) : Prop :=
  EqOn f.M g.M levels ∧ EqOn f.u g.u levels ∧ EqOn f.r g.r band ∧ EqOn f.z g.z band

/-- K in (5.7). -/
def K (z x : ℝ) := 2 * min (1 - z) (1 - x) / B z

/-- In the variable y, ∂ξ = B ∂y. -/
def L₀ (h : ℝ → ℝ) (y : ℝ) := B y ^ 2 * deriv (deriv h) y - 4 * y * B y * deriv h y

/-- Full varying-measure derivative (5.8), including both endpoint atoms. -/
def linear (f : Shape) (w h : ℝ → ℝ) (y : ℝ) : ℝ :=
  let term := fun s => (f.P s y - f.mean w y) * (h (f.z s) - h y)
  f.second w y * L₀ h y + 2 / f.travel w *
    (w sLow * term sLow - w sHigh * term sHigh + ∫ s in band, deriv w s * term s)

/-- Solution on the infinite past in (5.7)–(5.10). At time zero the derivative
is one-sided. Growth is measured only below level one. -/
def Past (f : Shape) (w : ℝ → ℝ) (h g : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry h) (Iic (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Iic (0 : ℝ),
    IntegrableOn (fun y => (1 - y) * g τ y) levels ∧
    (∫ y in levels, (1 - y) * g τ y) = 0 ∧ h τ 0 = 0 ∧
    ∀ y ∈ levels, h τ (-y) = h τ y ∧ |g τ y| ≤ C * B y ^ (-(5 : ℝ) / 4) ∧
      IntegrableOn (fun x => K y x * g τ x) levels ∧
      h τ y = (∫ x in levels, K y x * g τ x) ∧
      HasDerivWithinAt (fun a => h a y) (linear f w (h τ) y - linear f w (h τ) 0) (Iic 0) τ

/-- The two independent outputs of Proposition 5.2 at an actual stationary shape. -/
def RigidLimit (d : ℝ) (w : ℝ → ℝ) (f : Shape) : Prop :=
  (∀ G, Occurs d G → ∀ τ : ℝ, SameShape (G τ) f) ∧
  ∀ h g, Past f w h g → ∀ τ ∈ Iic (0 : ℝ), ∀ y ∈ levels, h τ y = 0

/-- Relative height above the observation floor. -/
def gap (d : ℝ) := (sLow - floorS d) / (sHigh - sLow)

/-- The inverse-position comparison in §6, including all d ≥ 0. -/
def FarComparisonGoal : Prop :=
  ∀ d : ℝ, floorS d < sLow → 5 / 3 ≤ gap d → ∀ w, Speed w →
    ∀ f, Anchor d w f → RigidLimit d w f

end PeriodicFronts.Plan
