module
public import Solutions.CappedRecovery
public import Solutions.MixKato
public import Solutions.Balance
public import Solutions.ScalarSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transport and test functions on positive time strips
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

def rate (ε : ℝ) (h β j : ST) : ST := fun t x =>
  ε * spatialD (spatialD h) t x - β t x * spatialD h t x - spatialD β t x * h t x + j t x

structure Drift (ε : ℝ) (h β j : ST) : Prop where
  pos : 0 < ε
  smooth : SpatialRegular h
  speed : OnStrips β
  slope : OnStrips (spatialD β)
  spatial : SpatialDeriv β (spatialD β)
  source : OnStrips j
  law : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => h s x) (rate ε h β j t x) t
  finite : ∀ t, 0 < t → Integrable (h t)
  tails : ∀ t, 0 < t →
    (Tendsto (h t) atBot (𝓝 0) ∧ Tendsto (h t) atTop (𝓝 0)) ∧
    Tendsto (spatialD h t) atBot (𝓝 0) ∧ Tendsto (spatialD h t) atTop (𝓝 0)

structure Test (W P : ST) : Prop where
  smooth : SpatialRegular W
  deriv : OnStrips P
  time : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => W s x) (P t x) t
  nn : ∀ t, 0 < t → ∀ x, 0 ≤ W t x

def adjoint (ε : ℝ) (β W P : ST) : ST := fun t x =>
  P t x + ε * spatialD (spatialD W) t x + β t x * spatialD W t x

def factor (ε : ℝ) (β W : ST) : ST := fun t x =>
  ε * spatialD W t x + W t x * β t x

def loss (ε : ℝ) (β W P : ST) : ST := fun t x =>
  |adjoint ε β W P t x| + |W t x * spatialD β t x|

def endCost (ε : ℝ) (β W : ST) : ST := fun t x =>
  |ε * W t x| + |factor ε β W t x|

theorem strip_abs (hh : OnStrips h) : OnStrips (fun t x => |h t x|) := by
  refine ⟨hh.cont.abs,fun l r hl => ?_⟩
  obtain ⟨C,hc,he⟩ := hh.bounded l r hl
  exact ⟨C,hc,fun t ht x => by rw [abs_abs]; exact he _ ht _⟩

theorem Drift.rate_reg (d : Drift ε h β j) : OnStrips (rate ε h β j) :=
  ((((OnStrips.const ε).mul d.smooth.two).sub (d.speed.mul d.smooth.one)).sub
    (d.slope.mul d.smooth.zero)).add d.source

theorem Drift.adjoint_reg (d : Drift ε h β j) (w : Test W P) :
    OnStrips (adjoint ε β W P) :=
  (w.deriv.add ((OnStrips.const ε).mul w.smooth.two)).add (d.speed.mul w.smooth.one)

theorem Drift.loss_reg (d : Drift ε h β j) (w : Test W P) : OnStrips (loss ε β W P) :=
  (strip_abs (d.adjoint_reg w)).add (strip_abs (w.smooth.zero.mul d.slope))

theorem Drift.end_reg (d : Drift ε h β j) (w : Test W P) : OnStrips (endCost ε β W) :=
  (strip_abs ((OnStrips.const ε).mul w.smooth.zero)).add
    (strip_abs (((OnStrips.const ε).mul w.smooth.one).add (w.smooth.zero.mul d.speed)))

end Transport

end Attract

end PeriodicFronts
