module
public import ProofInterfaces.Averaging
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Near-threshold proof obligations in §7 and Appendix A

The functions below evaluate the moving entropy and all four response terms
on a rescaled physical limit. The estimate requested of the computation is
an inequality on these responses. No certificate or proof is imported.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

/-- Observation width Δs. -/
def width := sHigh - sLow

/-- Mass range for the energy method. -/
def Near (d : ℝ) := 0 < gap d ∧ gap d ≤ 5 / 3

/-- Uniqueness among stationary limits, and the linear conclusion of Lemma 7.1. -/
def NearComparisonGoal : Prop :=
  ∀ d : ℝ, Near d → ∀ w, Speed w → ∀ f, Anchor d w f →
    (∀ g, Anchor d w g → SameShape g f) ∧
    ∀ h g, Past f w h g → ∀ τ ∈ Iic (0 : ℝ), ∀ y ∈ levels, h τ y = 0

/-- At a single time use the length and pressure units of §7.2.
V is the trial inverse derivative, Z the trial crossing, raw the uncapped
exterior width, c the comparison pressure and p₀ its projection. -/
structure Trial where
  f : Shape
  w : ℝ → ℝ
  V : ℝ → ℝ → ℝ
  Z : ℝ → ℝ
  raw : ℝ → ℝ → ℝ
  ρ : ℝ
  c : ℝ
  p₀ : ℝ

namespace Trial

def z (b : Trial) := b.f.z sLow

def v (b : Trial) (y : ℝ) := (b.f.u y + b.f.r sLow) / width

def Dₛ (b : Trial) (s : ℝ) := (b.f.r s - b.f.r sLow) / width

def h (b : Trial) (y : ℝ) := width * b.f.mean b.w y

/-- f in the gradient and projection formulae. -/
def deviation (b : Trial) (y : ℝ) := b.h y - b.h b.z

def q (b : Trial) (p y s : ℝ) := 1 / (b.V y p + b.Dₛ s)

def clock (b : Trial) (s : ℝ) := b.w s * b.f.j s / width

def tailMass (b : Trial) (l : ℝ) := 2 * ∫ x in Ioo 0 l, x * b.v (1 - x)

def trialMass (b : Trial) (p l : ℝ) := 2 * ∫ x in Ioo 0 l, x * b.V (1 - x) p

def W (b : Trial) (y p : ℝ) :=
  if y = 1 then min b.ρ (1 - b.Z p) else min b.ρ (b.raw y p)

def factor (b : Trial) (y p : ℝ) :=
  if y ≤ b.z then 1 else (1 - y) / b.W y p

/-- The two mass constraints, the positive pressure inversion and the capped
length. V is even for negative trial crossings. All pressure endpoints are positive. -/
def Matches (b : Trial) (d : ℝ) (w : ℝ → ℝ) (f : Shape) : Prop :=
  b.f = f ∧ b.w = w ∧ 0 < b.c ∧ b.z ∈ Ioo (0 : ℝ) 1 ∧
  b.ρ ∈ Ioo (0 : ℝ) 1 ∧ |d| / width * b.ρ ^ 2 = gap d * (1 - b.ρ) ∧
  1 - b.z ≤ b.ρ ∧ (∫ y in Ico 0 b.z, b.v y) = |d| / width ∧
  b.tailMass (1 - b.z) = gap d ∧
  0 < b.Z b.c ∧ (∫ y in Ico 0 (b.Z b.c), b.V y b.c) = |d| / width ∧
  b.p₀ ∈ b.h '' Icc 0 b.z ∧ (∀ y ∈ Icc 0 b.z, |b.p₀ - b.c| ≤ |b.h y - b.c|) ∧
  (∀ y ∈ levels, 0 < b.h y ∧ b.V y (b.h y) = b.v y) ∧
  ∀ p : ℝ, 0 < p → b.Z p ∈ Ioo (-1 : ℝ) 1 ∧
    b.trialMass p (1 - b.Z p) = gap d ∧
    (∀ y ∈ levels, 0 < b.V y p ∧ b.V (-y) p = b.V y p ∧
      IntegrableOn (fun s => b.clock s * b.q p y s) band ∧
      (∫ s in band, b.clock s * b.q p y s) = p * B y * (f.travel w / width)) ∧
    (∀ y ∈ Ico b.z 1, b.raw y p ∈ Ioo (0 : ℝ) 2 ∧
      b.trialMass p (b.raw y p) = b.trialMass p (1 - y) + (gap d - b.tailMass (1 - y)))

/-- Oriented pressure integral in the entropy density. -/
def energy (b : Trial) (y : ℝ) :=
  ∫ p in b.c..b.h y, b.factor y p * (b.V y p - b.v y)

def H (b : Trial) := ∫ y in levels, b.energy y

def inside (b : Trial) (y : ℝ) := B y * deriv b.h y ^ 2 + b.deviation y ^ 2

def outside (b : Trial) (y : ℝ) := b.factor y (b.h y) * B y * deriv b.h y ^ 2

def Ni (b : Trial) := Real.sqrt (∫ y in Ico 0 b.z, b.inside y)

def No (b : Trial) := Real.sqrt (∫ y in Ico b.z 1, b.outside y)

def Eo (b : Trial) := Real.sqrt (b.ρ * (1 - b.z) / 2) / (2 - (1 - b.z))

def boundary (b : Trial) := ∫ y in Ico b.z 1,
  b.factor y (b.h y) * (1 - y) * b.deviation y * deriv b.h y

/-- Signed response on the actual interior deviation, with both atoms of dω₁. -/
def response (b : Trial) (p y : ℝ) : ℝ :=
  let g := fun s => (b.q p y s - p * B y) * b.deviation (b.f.z s)
  (b.w sLow * g sLow - b.w sHigh * g sHigh + ∫ s in band, deriv b.w s * g s) /
    (∫ s in band, b.clock s * b.q p y s ^ 2)

def primitive (b : Trial) (p y : ℝ) :=
  ∫ x in Ico 0 y, min 1 ((1 - x) / b.W y p) * b.response p x

/-- The four lines in the projection identity, before doubling. -/
def first (b : Trial) :=
  ∫ y in Ico 0 b.z, ∫ p in b.p₀..b.h y, b.response p y

def second (b : Trial) :=
  ∫ p in b.p₀..b.h b.z, b.primitive p 1 - b.primitive p b.z

def third (b : Trial) :=
  ∫ p in b.c..b.p₀, b.primitive p 1

def fourth (b : Trial) :=
  ∫ y in Ico b.z 1, (b.primitive (b.h y) 1 - b.primitive (b.h y) y) * deriv b.h y

/-- Regularity and finiteness for the entropy identity. -/
def Finite (b : Trial) : Prop :=
  IntegrableOn b.energy levels ∧ IntegrableOn b.inside (Ico 0 b.z) ∧
  IntegrableOn b.outside (Ico b.z 1) ∧
  (∀ y ∈ levels, DifferentiableWithinAt ℝ b.h levels y ∧
    IntervalIntegrable (fun p => b.factor y p * (b.V y p - b.v y)) volume b.c (b.h y)) ∧
  IntegrableOn (fun y => b.factor y (b.h y) * (1 - y) * b.deviation y * deriv b.h y) (Ico b.z 1) ∧
  (∀ y ∈ Ico 0 b.z, IntervalIntegrable (fun p => b.response p y) volume b.p₀ (b.h y)) ∧
  IntegrableOn (fun y => ∫ p in b.p₀..b.h y, b.response p y) (Ico 0 b.z) ∧
  IntervalIntegrable (fun p => b.primitive p 1 - b.primitive p b.z) volume b.p₀ (b.h b.z) ∧
  IntervalIntegrable (fun p => b.primitive p 1) volume b.c b.p₀ ∧
  IntegrableOn (fun y => (b.primitive (b.h y) 1 - b.primitive (b.h y) y) * deriv b.h y)
    (Ico b.z 1) ∧
  (∀ p : ℝ, 0 < p → ∀ y ∈ Icc b.z 1,
    IntegrableOn (fun x => min 1 ((1-x) / b.W y p) * b.response p x) (Ico 0 y)) ∧
  (∀ p : ℝ, 0 < p → ∀ y ∈ levels,
    0 < (∫ s in band, b.clock s * b.q p y s ^ 2) ∧
    IntegrableOn (fun s => deriv b.w s * ((b.q p y s - p * B y) * b.deviation (b.f.z s))) band)

end Trial

/-- Rescaled time is 2τ/(Δs)². -/
def OnLimit (d : ℝ) (w : ℝ → ℝ) (G : ℝ → Shape) (A : ℝ → Trial) : Prop :=
  ∀ t, (A t).Matches d w (G (t * width ^ 2 / 2)) ∧ (A t).Finite

/-- Combined differential identity of Lemmas 7.2 and 7.3 and the compactness
needed to use dissipation on an entire time axis. -/
def Entropy (A : ℝ → Trial) : Prop :=
  let H := fun t => (A t).H
  (∃ L : ℝ, ∀ t, H t ≤ L) ∧
  (∀ t : ℝ, let b := A t
    0 ≤ H t ∧ (H t = 0 ↔ ∀ y ∈ levels, b.h y = b.c) ∧
    0 ≤ b.Eo ∧ b.Eo ≤ 1 / Real.sqrt 2 ∧ |b.boundary| ≤ b.Eo * b.No ^ 2 ∧
    DifferentiableAt ℝ H t ∧
    2 * deriv H t = -b.Ni ^ 2 - b.No ^ 2 - b.boundary +
      2 * (b.first + b.second + b.third + b.fourth)) ∧
  (∀ t : ℕ → ℝ, Tendsto t atTop atBot →
    Tendsto (fun i => (A (t i)).Ni ^ 2 + (A (t i)).No ^ 2) atTop (𝓝 0) →
    ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j => H (t (i j))) atTop (𝓝 0))

def EntropyGoal : Prop :=
  ∀ d : ℝ, Near d → ∀ w, Speed w → ∀ G, Occurs d G → Averaged w G →
    ∃ A : ℝ → Trial, OnLimit d w G A ∧ Entropy A

/-- The response bounds needed downstream of (7.33). Each line of the
projection identity enters twice. The same witnesses must satisfy the Schur bound. -/
def Controlled (b : Trial) : Prop :=
  ∃ a b₀ α J J₀ T : ℝ, 0 ≤ a ∧ 0 ≤ b₀ ∧ 0 ≤ α ∧ 0 ≤ J ∧ 0 ≤ J₀ ∧ 0 ≤ T ∧
    2 * b.first ≤ a * b.Ni ^ 2 ∧ 2 * b.second ≤ b₀ * b.Ni ^ 2 ∧
    2 * b.third ≤ 2 * α * J * b.Ni * b.No ∧
    2 * b.fourth ≤ 2 * J₀ * T * b.Ni * b.No ∧
    a + b₀ + (α * J + J₀ * T) ^ 2 / (1 - b.Eo) ≤ 31 / 32

/-- Instantaneous estimates must be applied to each actual trajectory. -/
def MassFormAt (d : ℝ) : Prop :=
  ∀ w, Speed w → ∀ G, Occurs d G → Averaged w G →
    ∀ A, OnLimit d w G A → ∀ t : ℝ, Controlled (A t)

/-- Appendix A.6. The open endpoint is never included. -/
def OpenEndGoal : Prop :=
  ∀ d : ℝ, Near d → gap d ≤ Real.exp (-32) → MassFormAt d

/-- The nine exact breakpoints in Appendix A.7. -/
def cut : Fin 9 → ℝ
  | 0 => 1 / 2 ^ 47
  | 1 => 1 / 2 ^ 29
  | 2 => 1 / 2 ^ 17
  | 3 => 1 / 2 ^ 10
  | 4 => 1 / 2 ^ 6
  | 5 => 1 / 8
  | 6 => 1 / 2
  | 7 => 1
  | 8 => 5 / 3

/-- Every band is closed at both ends. The recorded numbers of cells
supply no hypothesis in this proposition. -/
def BoundedCoverGoal : Prop :=
  ∀ i : Fin 8, ∀ d : ℝ, Near d →
    gap d ∈ Icc (cut i.castSucc) (cut i.succ) → MassFormAt d

/-- Proposition 7.4 applied to the actual responses across the overlap. -/
def MassFormGoal : Prop :=
  ∀ d : ℝ, Near d → MassFormAt d

/-- Nonlinear conclusion after the backward compactness argument, together
with the separate linear result. -/
def NearRigidityGoal : Prop :=
  ∀ d : ℝ, Near d → ∀ w, Speed w → ∀ f, Anchor d w f → RigidLimit d w f

end PeriodicFronts.Plan
