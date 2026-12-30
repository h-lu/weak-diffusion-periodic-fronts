module
public import Solutions.ResidualPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local tests for the excess integral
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

theorem compare_end (hy : y ∈ levels) (he : y ≤ r) (hs : 0 ≤ s)
    (hp : s ≤ p*Sweep.reach f) :
    s*B r ≤ p*(B y*Sweep.reach f) := by
  rw [mul_left_comm p, mul_comm (B y)]
  refine (mul_le_mul_of_nonneg_left ?_ hs).trans
    (mul_le_mul_of_nonneg_right hp (B_pos (levels_open hy)).le)
  exact sub_le_sub_left (pow_le_pow_left₀ hy.1 he 2) _

variable (hf : f.Valid d)
include hf

theorem level_gain (hy : y ∈ Ico 0 (f.z sLow)) (hey : y ≤ r)
    (ht : t ∈ Ico 0 1) (he : 2*t*scaledMass d ≤ (1-t)*Sweep.reach f*(f.z sLow-r))
    (hw : Speed w) :
    525/548*(2*(t+t^3/3+t^5/5)) ≤ press f w y*(B y*Sweep.reach f) := by
  exact mass_floor hf hw hy ht (he.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hey _) (mul_nonneg (sub_pos.mpr ht.2).le (Sweep.reach_pos hf).le)))

variable (h : RationalResponse.Caps d f w a c) (hw : Speed w)
include h hw

theorem box (hr : Regular f w) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : ∀ y ∈ Ico 0 (f.z sLow), y ≤ r → u ≤ TrialFlow.project d f w * (B y*Sweep.reach f))
    (hv' : ∀ y ∈ Ico 0 (f.z sLow), y ≤ r → v ≤ press f w y * (B y*Sweep.reach f))
    (hs : 0 ≤ s) (hm : min a (c*RationalResponse.factor u v) ≤ D.eval l + s)
    (hh : √(distance (f.z sLow)/4+7/10) ≤ H)
    (hc : (r-l)*(s*H) ≤ C) :
    Cell (excess d f w D) (f.z sLow) ((TrialFlow.trial d f w).Ni^2) l r C := by
  refine rectangle (excess_int hf hw D) (sq_nonneg _) hlr
    (mul_nonneg hs ((sqrt_nonneg _).trans hh)) ?_ hc
  intro y hy hey
  exact point h hf hw hr hy hu hv (hu' _ hy hey.2.le) (hv' _ hy hey.2.le) hs
    (hm.trans (add_le_add_left (eval_mono D hl hey.1) _)) hh

end Residual

end PeriodicFronts
