module
public import Solutions.MeanTraceMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact integrals for the quadratic spatial test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

theorem moment_norm (hz : z ∈ levels) (a b : ℝ) :
    gram z (moment a b) (moment a b) = a^2*z+b^2*(z^3/3-z^5/5) := by
  let F := fun t : ℝ => a^2*t+b^2*(t^3/3-t^5/5)
  have hd (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt F (summand (moment a b) (moment a b) t) t := by
    refine (((hasDerivAt_id' t).const_mul (a^2)).add
      (((((hasDerivAt_id' t).pow 3).div_const 3).sub
        (((hasDerivAt_id' t).pow 5).div_const 5)).const_mul (b^2))).congr_deriv ?_
    have hh := B_pos (levels_open (shorter hz ht))
    simp only [summand,moment,Pi.pow_apply,Nat.cast_ofNat]
    field_simp
    unfold B
    ring
  rw [gram,integrate hz.1 (gram_int _ _ le_rfl hz hz.1)
    (fun t ht => (hd t ht).continuousAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))]
  simp [F]

theorem moment_piece (hl : 0 ≤ l) (hr : r ∈ levels) (hlr : l ≤ r)
    (a b c : ℝ) (h : ∀ t ∈ Ioo l r, (point x).slope t = t-c) :
    (∫ t in l..r, summand (moment a b) (point x) t) =
      a*r + b*(r^3/3-c*r^2/2) - (a*l + b*(l^3/3-c*l^2/2)) := by
  refine integrate (U := fun t => a*t + b*(t^3/3-c*t^2/2)) hlr
    (gram_int _ _ hl hr hlr) (fun _ _ => by fun_prop) ?_
  intro t ht
  refine (((hasDerivAt_id' t).const_mul a).add
    (((((hasDerivAt_id' t).pow 3).div_const 3).sub
      ((((hasDerivAt_id' t).pow 2).const_mul c).div_const 2)).const_mul b)).congr_deriv ?_
  have hh := B_pos (levels_open (shorter hr (show t ∈ Icc 0 r from
    ⟨hl.trans ht.1.le,ht.2.le⟩)))
  unfold summand
  rw [h t ht]
  simp only [moment,point,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem moment_pair (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (a b : ℝ) :
    gram z (moment a b) (point x) = a*z + b*(z^3/3-(z^2-x^2)/2) := by
  have hi := shorter hz hx
  rw [gram,← intervalIntegral.integral_add_adjacent_intervals
    (gram_int _ _ le_rfl hi hx.1) (gram_int _ _ hx.1 hz hx.2),
    moment_piece le_rfl hi hx.1 a b 0 (fun _ ht => by simp [point,ht.2.le]),
    moment_piece hx.1 hz hx.2 a b 1 (fun _ ht => by simp [point,not_le.mpr ht.1])]
  ring

end MeanTrace

end PeriodicFronts
