module
public import Solutions.HighPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior radii on a distance slab
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {J L : ℝ}

def cubic (v : ℝ) := 1+v+v^2/2+v^3/6

theorem cubic_le (hv : 0 ≤ v) : cubic v ≤ exp v := by
  have he := Real.sum_le_exp_of_nonneg hv 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  unfold cubic
  linarith only [he]

theorem large_exp (hv : 0 ≤ v) (he : 6+v ≤ X) : 400*cubic v ≤ exp X :=
  (mul_le_mul six_exp (cubic_le hv) (by unfold cubic; positivity) (exp_pos _).le).trans
    ((exp_add 6 v).ge.trans (exp_le_exp.mpr he))

theorem decay_radius (hz : z ∈ levels) (hv : 0 ≤ v) (he : 6+v ≤ distance z)
    (hr : 0 ≤ ρ) (ht : 85/10000 ≤ ρ*cubic v) :
    57/10*(1-z) ≤ ρ^2 := by
  have hh : 34/10 ≤ ρ*exp (distance z) := by
    linarith only [ht,mul_le_mul_of_nonneg_left (large_exp hv he) hr]
  have hu := pow_le_pow_left₀ (by norm_num) hh 2
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat] at hu
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hz.2.le),
    congrArg (ρ^2*·) (EndGap.exponential hz),mul_le_mul_of_nonneg_left hz.2.le (sq_nonneg ρ),
    hz.2]

variable (h : Zone d f w)
include h

theorem Zone.radii (hv : 0 ≤ v) (he : 6+v ≤ distance (f.z sLow))
    (hr : ρ ∈ Icc (0:ℝ) 1) (ht : 85/10000 ≤ ρ*cubic v) :
    capLength d ≤ ρ ∧ 1-f.z sLow ≤ ρ/2 := by
  have hi := decay_radius (h.valid.level low_band) hv he hr.1 ht
  constructor
  · apply le_of_sq_le_sq _ hr.1
    linarith only [hi,h.rho_sq,h.size,(h.valid.level low_band).2]
  linarith only [hi,mul_nonneg hr.1 (sub_nonneg.mpr hr.2),hr.1]

end HighZone

end PeriodicFronts
