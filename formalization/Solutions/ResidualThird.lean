module
public import Solutions.ResidualRamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tiled control of the oriented pressure primitive
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

def piece (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q y : ℝ) :=
  |ResponseChord.slice d f w p q y|

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem piece_int (hp : 0 < p) (he : p ≤ q) :
    IntegrableOn (piece d f w p q) (Ico 0 1) :=
  (ResponseChord.slice_int hn hf hw hp he).abs

theorem third_box (h : RationalResponse.Caps d f w a c)
    (hp : 0 < p) (he : p ≤ q) (hk : 0 < k) (hW : ∀ t ∈ Icc p q, k ≤ CutCost.widthEnd d f w t)
    (hlr : l ≤ r) (hr : r ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : ∀ y ∈ levels, y ≤ r → u ≤ p*(B y*Sweep.reach f))
    (hv' : ∀ y ∈ levels, y ≤ r → v ≤ q*(B y*Sweep.reach f))
    (hc : min (r-l) ((r-l)*(1-(l+r)/2)/k)*(c*RationalResponse.factor u v) ≤ C) :
    Cell (piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni) l r C := by
  refine ramp (piece_int hn hf hw hp he) (mul_nonneg (sub_nonneg.mpr he) (Ni_nonneg _ _ _))
    hk hlr hr (mul_nonneg h.rate (RationalResponse.factor_pos hu hv).le) ?_ hc
  intro y hy hey
  refine (LateTrace.clipped h hf hw hn hy hp he hk hW hu hv
    (hu' _ hy hey.2.le) (hv' _ hy hey.2.le)).trans_eq ?_
  ring

theorem ordered (hp : 0 < p) (he : p ≤ q)
    (hc : Cell (piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni) 0 1 C) :
    |∫ t in p..q, (TrialFlow.trial d f w).primitive t 1| ≤
      C *((q-p)*(TrialFlow.trial d f w).Ni) := by
  rw [ResponseChord.swap hn hf hw hp he]
  exact abs_integral_le_integral_abs.trans (hc.full le_rfl)

theorem oriented (hp : 0 < p) (hq : 0 < q)
    (hc : Cell (piece d f w (min p q) (max p q)) 1
      ((max p q-min p q)*(TrialFlow.trial d f w).Ni) 0 1 C) :
    |∫ t in p..q, (TrialFlow.trial d f w).primitive t 1| ≤
      C * (|q-p| *(TrialFlow.trial d f w).Ni) := by
  have hj := ordered hn hf hw (lt_min hp hq) min_le_max hc
  rcases le_total p q with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    simpa only [min_eq_left he,max_eq_right he] using hj
  rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
  simpa only [min_eq_right he,max_eq_left he] using hj

end Residual

end PeriodicFronts
