module
public import Solutions.SweepPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided exponential bounds for the normalized velocity product
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def productLo (q : ℝ) := max (1-52191/100000*q) (q / (exp (548/525*q)-1))
def productHi (q : ℝ) := min 1 (q / (exp (lowerLog q)-1))

theorem lowerLog_pos (hq : 0 < q) : 0 < lowerLog q :=
  lt_max_of_lt_left (by positivity)

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem product_eq (hv : 0 < v) (m : ℝ) :
    m*v = (m*reach f)/(exp (ell f v)-1) := by
  rw [eq_div_iff (sub_pos.mpr (one_lt_exp_iff.mpr (ell_pos hf hv))).ne',exp_ell hf hv]
  field_simp
  ring

include hw

theorem product_bounds (hx : x ∈ openLevels) (hp : 0 < p) :
    p*B x*velocity f w x p ∈
      Icc (productLo (p*B x*reach f)) (productHi (p*B x*reach f)) := by
  have hv := velocity_pos hf hw hx hp
  have ht := mul_pos hp (B_pos hx)
  have hq := mul_pos ht (reach_pos hf)
  have he : gain f w (velocity f w x p) = p*B x*reach f := by
    rw [gain,mean_velocity hf hw hx hp]
  have hi := pressure_range hf hw hv he hq
  have hh := product_eq hf hv (p*B x)
  refine ⟨max_le (product_support hf hw hx hp) ?_,le_min ?_ ?_⟩
  · rw [hh]
    exact div_le_div_of_nonneg_left hq.le (sub_pos.mpr (one_lt_exp_iff.mpr (ell_pos hf hv)))
      (sub_le_sub_right (exp_le_exp.mpr hi.2) _)
  · exact (mul_le_mul_of_nonneg_left (vel_bounds hf hw hx hp).2 ht.le).trans_eq
      (mul_one_div_cancel ht.ne')
  rw [hh]
  exact div_le_div_of_nonneg_left hq.le
    (sub_pos.mpr (one_lt_exp_iff.mpr (lowerLog_pos hq)))
    (sub_le_sub_right (exp_le_exp.mpr hi.1) _)

theorem trial_product (hy : y ∈ levels) (hp : 0 < p) :
    let b := TrialFlow.trial d f w
    let q := p * B y * b.Dₛ sHigh
    p * B y * b.V y p ∈ Icc (productLo q) (productHi q) :=
  product_bounds hf hw (levels_open hy) hp

end Sweep

end PeriodicFronts
