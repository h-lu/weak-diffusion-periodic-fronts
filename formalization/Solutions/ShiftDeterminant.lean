module
public import Solutions.ShiftDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The same two-term determinant governs the interior and exterior displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def reserve (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  scaledMass d + correction d f w p 1

def det (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p u v : ℝ) :=
  (reserve d f w p * u - term d f w p 1 * v) / endPrice d f w p

def residue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  reducedTerm d f w p 1 / endPrice d f w p

def secOffset (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  takeUp f w x (CenterLaw.base f w) (press f w x) * Sweep.reach f

def localError (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  CenterLaw.direct d f w x - dev f w x * slope f w * secOffset f w x

def remoteError (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  diffPrim d f w x - slope f w * termDiff d f w x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem reserve_pos (hp : 0 < p) : 0 < reserve d f w p := by
  rw [reserve,correction_one]
  exact add_pos (scaled_pos hn) (div_pos hn.1 (mul_pos two_pos (CutCost.end_mem hn hf hw hp).1))

theorem det_identity (hp : 0 < p) (u v : ℝ) :
    slope f w * u - ratio d f w p * (u+v) =
      slope f w * det d f w p u v - residue d f w p * (u+v) := by
  have he := end_price_pos hn hf hw hp
  have hj : endPrice d f w p = term d f w p 1 + reserve d f w p := rfl
  rw [ratio,det,residue,reduced_term_eq hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    CenterLaw.full]
  field_simp
  rw [hj]
  ring

theorem inside_det (hp : 0 < p) (hx : x ∈ levels) :
    inside d f w (ratio d f w p) x =
      dev f w x * (slope f w * det d f w p (secOffset f w x) (low f x)
                    - residue d f w p * load f w x) + localError d f w x := by
  have he : load f w x = secOffset f w x + low f x := add_comm _ _
  rw [inside,drive_eq hf hw hx,he,← det_identity hn hf hw hp,localError]
  ring

theorem outside_det (hp : 0 < p) (y : ℝ) :
    outside d f w (ratio d f w p) y =
      slope f w * det d f w p (termDiff d f w y) (corrDiff d f w y) -
      residue d f w p * tailDrive d f w y + remoteError d f w y := by
  rw [outside,tailDrive,← det_identity hn hf hw hp,remoteError]
  ring

end ShiftMode

end PeriodicFronts
