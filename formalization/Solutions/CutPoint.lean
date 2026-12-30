module
public import Solutions.CutSecants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed point coefficients in the interface term
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def pointSize (f : Shape) (w : ℝ → ℝ) (x v : ℝ) :=
  dualRate f w v * √(diag (f.z sLow) x)

def pointPair (f : Shape) (w : ℝ → ℝ) (x v : ℝ) :=
  pairing f w v (probe (f.z sLow) x)

def pointBand (f : Shape) (w : ℝ → ℝ) (x a b : ℝ) :=
  ∀ v : ℝ, 0 < v →
    pointSize f w x v - pointPair f w x v ≤ a ∧
    pointSize f w x v + pointPair f w x v ≤ b

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem pair_abs (hv : 0 < v) (x : ℝ) : |pointPair f w x v| ≤ pointSize f w x v :=
  pairing_bound hn hf hw hv _

theorem point_limits (x : ℝ) :
    let L := 2 * ceiling f * √(diag (f.z sLow) x)
    pointBand f w x L L := by
  intro L v hv
  have hb := abs_le.mp (pair_abs hn hf hw hv x)
  have hu : pointSize f w x v ≤ ceiling f * √(diag (f.z sLow) x) :=
    mul_le_mul_of_nonneg_right (dualRate_le hf hw hv) (sqrt_nonneg _)
  unfold L
  constructor <;> linarith only [hb.1,hb.2,hu]

def oriented (f : Shape) (w : ℝ → ℝ) (p x y : ℝ) :=
  (2*(press f w (f.z sLow) - press f w x)) * TrialFlow.response f w p y

variable (hr : Regular f w)
include hr

theorem point_interval (hx : x ∈ Icc 0 (f.z sLow)) (hp : 0 < p)
    (hy : y ∈ levels) (h : pointBand f w x a b) :
    oriented f w p x y ≤ (TrialFlow.trial d f w).Ni^2 * a ∧
      -oriented f w p x y ≤ (TrialFlow.trial d f w).Ni^2 * b := by
  let Q := TrialFlow.trial d f w
  let v := velocity f w y p
  have hi : |2*(press f w x - press f w (f.z sLow))*Q.response p y -
        Q.Ni^2*pointPair f w x v| ≤ Q.Ni^2 * pointSize f w x v :=
    rank_point hn hf hw hr hp hy hx
  rw [show Q.response p y = _ from response_eq hf hw hy hp] at hi
  have hh := abs_le.mp hi
  obtain ⟨h₁,h₂⟩ := h v (velocity_pos hf hw (levels_open hy) hp)
  change oriented f w p x y ≤ Q.Ni^2*a ∧ -oriented f w p x y ≤ Q.Ni^2*b
  unfold oriented
  constructor
  · linarith only [hh.1,mul_le_mul_of_nonneg_left h₁ (sq_nonneg Q.Ni)]
  linarith only [hh.2,mul_le_mul_of_nonneg_left h₂ (sq_nonneg Q.Ni)]

end CutCost

end PeriodicFronts
