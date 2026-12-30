module
public import Solutions.TransportPhysical
public import Solutions.StretchedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial and temporal derivatives of the bounded exponential test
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

def gate (v : ℝ) := v*(1-v)

theorem cut_gate (ν r x : ℝ) :
    0 ≤ gate (cut ν r x) ∧ gate (cut ν r x) ≤ cut ν r x :=
  ⟨mul_nonneg (cut_pos _ _ _).le (sub_nonneg.mpr (cut_lt _ _ _).le),
    mul_le_of_le_one_right (cut_pos _ _ _).le (sub_le_self _ (cut_pos _ _ _).le)⟩

theorem spread_dx (ν x : ℝ) :
    HasDerivAt (spread ν) (ν * tanh (ν*x) * spread ν x) x := by
  have hh := (hasDerivAt_id' x).const_mul ν
  refine (hh.exp.fun_add hh.neg.exp).congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [Real.tanh_eq,mul_assoc,spread,div_mul_cancel₀ _ (add_pos (exp_pos _) (exp_pos _)).ne']
  ring

theorem cut_dx (ν r x : ℝ) :
    HasDerivAt (cut ν r) (ν * tanh (ν*x) * gate (cut ν r x)) x := by
  have hh := spread_dx ν x
  refine (hh.fun_div (hh.const_add (exp r))
    (add_pos (exp_pos r) (spread_pos ν x)).ne').congr_deriv ?_
  unfold gate cut
  have hp := add_pos (exp_pos r) (spread_pos ν x)
  field_simp

theorem cut_dr {R : ℝ → ℝ} (h : HasDerivAt R v t) (ν x : ℝ) :
    HasDerivAt (fun u => cut ν (R u) x) (-v * gate (cut ν (R t) x)) t := by
  have hp := add_pos (exp_pos (R t)) (spread_pos ν x)
  refine ((hasDerivAt_const t (spread ν x)).fun_div
    (h.exp.add_const (spread ν x)) hp.ne').congr_deriv ?_
  unfold gate cut
  field_simp
  ring

theorem gate_dx {f : ℝ → ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun z => gate (f z)) (v*(1-2*f x)) x :=
  (h.fun_mul (h.const_sub 1)).congr_deriv (by ring)

theorem probe_dx (d ν : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (probe d ν R t)
      (ν*tanh (ν*(x-d))*gate (probe d ν R t x)) x := by
  simpa only [mul_one] using!
    (cut_dx ν (R t) (x-d)).comp x ((hasDerivAt_id' x).sub_const d)

end Attract

end PeriodicFronts
