module
public import Solutions.ZoomEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scaling the raw primitive independently of a fixed waiting time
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}


namespace Mode

def scale (P : Mode) (a : ℝ) : Mode where
  e t := a*P.e t
  G t x := a*P.G t x

theorem Equation.scale (hp : P.Equation ε η s E Q Z) (a : ℝ) :
    (P.scale a).Equation ε η s E Q Z := by
  refine ⟨⟨contDiff_const.mul hp.field,
    fun t {_} hx => contDiffAt_const.mul (hp.mass t hx)⟩,?_,?_,?_⟩
  · intro t x hx
    refine ((hp.primitive t hx).const_mul a).congr_deriv ?_
    simp only [Mode.scale,second_scale (hp.space t) a hx]
    ring
  · intro t ht
    refine ((hp.voltage ht).const_mul a).congr_deriv ?_
    simp only [Mode.scale]
    ring
  · intro t ht x hx
    simp only [Mode.scale,hp.even ht hx]

structure Bound (P : Mode) (C t : ℝ) : Prop where
  field : |P.e t| ≤ C
  mass : ∀ x ∈ openLevels, |P.G t x| ≤ C*√(B x)

theorem Bound.mono (hp : P.Bound C t) (hh : C ≤ L) : P.Bound L t :=
  ⟨hp.field.trans hh,fun x hx =>
    (hp.mass x hx).trans (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _))⟩

theorem Bound.normalize (hp : P.Bound C t) (hc : 0 < C) : (P.scale C⁻¹).Bound 1 t := by
  constructor
  · simp only [scale,abs_mul,abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left hp.field (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel₀ hc.ne')
  intro x hx
  simp only [scale,abs_mul,abs_of_pos (inv_pos.mpr hc)]
  exact (mul_le_mul_of_nonneg_left (hp.mass x hx) (inv_pos.mpr hc).le).trans_eq
    (by rw [← mul_assoc,inv_mul_cancel₀ hc.ne'])

theorem Fits.bound_change (hp : P.Fits J C b t) :
    (P.change J (fun _ => -b)).Bound C t := by
  simp only [Fits] at hp
  exact ⟨by simpa only [change,neg_mul,← sub_eq_add_neg] using hp.1,
    fun x hx => by simpa only [change,neg_mul,← sub_eq_add_neg] using hp.2 x hx⟩

theorem Regular.eligible (hp : P.Regular) (α : ℝ) : Zoom.Eligible α P.G (fun _ => 0) :=
  ⟨⟨_,(fun _ _ => 0),Zoom.warp_smooth hp α,contDiff_const,
      fun t x => by simp⟩,continuous_const⟩

theorem Equation.tested (hp : P.Equation ε η s E Q Z) (he : 0 < ε) (hb : P.Bound 1 t) :
    Zoom.Tested 0 ε (7/ε) Q P.G (fun _ => 0) t := by
  have hv : (0:ℝ) < 7/ε := by positivity
  refine ⟨fun x hx => ?_,⟨_,(hasDerivAt_const t (0:ℝ)).hasDerivWithinAt⟩,hp.space t,
    (7/ε)*P.e t,0,0,?_,by rw [abs_zero]; exact hv.le,by rw [abs_zero]; exact hv.le,
    fun x hx => ?_⟩
  · rw [Real.rpow_zero]
    simpa only [one_mul] using (hb.mass x hx).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_one.mpr (B_le_one x)) zero_le_one)
  · rw [abs_mul,abs_of_pos hv]
    exact mul_le_of_le_one_right hv.le hb.field
  · exact (hp.primitive t hx).hasDerivWithinAt.congr_deriv (by field_simp; ring)

end Mode


end PastFlow

end Attract

end PeriodicFronts
