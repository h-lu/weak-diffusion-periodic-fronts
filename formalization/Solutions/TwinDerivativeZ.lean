module
public import Solutions.TwinCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the stationary crossing on the open observation interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

theorem cross_deriv (hf : F.Valid d) (hv : s ∈ Ioo sLow sHigh) :
    HasDerivAt F.z (-(F.j s*F.z s)/F.vel s (F.z s)) s := by
  let z := clampBand F.z
  let r := clampBand F.r
  let Y := fun t => shapePosition F.evenSlope (r t)
  let D := fun t x => F.u x+r t
  let u := fun t => projIcc sLow sHigh band_order.le t
  have hc : Continuous z := clampBand_cont hf.1.2.2.2.2.2.1
  have hr : Continuous r := clampBand_cont hf.r_cont
  have hm (t : ℝ) : z t ∈ levels := hf.level (u t).property
  have he (t : ℝ) : Y t (z t) = |d| :=
    ((hf.position _ (hm t)).symm.trans (hf.crossing (u t).property))
  have hx (t x : ℝ) (hy : x ∈ levels) : HasDerivAt (Y t) (D t x) x :=
    (shapePosition_deriv hf.slope_cont _ (levels_open hy)).congr_deriv (by
      simp only [D,F.evenSlope_eq hy])
  have hd : ContinuousOn (Function.uncurry D) (plane levels) :=
    (hf.1.1.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ plane levels) => hp.2)).add
      (hr.comp continuous_fst).continuousOn
  have hp (t x : ℝ) (hy : x ∈ levels) : 0 < D t x := hf.vel_pos (u t).property hy
  have hv' := Ioo_subset_Icc_self hv
  have hz : z s = F.z s := clampBand_eq F.z hv'
  have hj : HasDerivAt r (F.j s) s :=
    (hf.shift_rate hv).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hv).mono fun _ h => clampBand_eq _ (Ioo_subset_Icc_self h))
  have ht : HasDerivAt (fun t => Y t (z s)) (F.j s * z s) s :=
    (hj.mul_const (z s)).const_add _
  have hu := Moving.implicit_level hc hm he hx hd hp ht
  rw [hz,show D s (F.z s) = F.vel s (F.z s) by
    unfold D r Shape.vel
    rw [clampBand_eq F.r hv']] at hu
  exact hu.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hv).mono fun _ h =>
    (clampBand_eq _ (Ioo_subset_Icc_self h)).symm)

theorem pressure_deriv (hf : F.Valid d) (hv : s ∈ Ioo sLow sHigh) (hx : x ∈ levels) :
    HasDerivAt (fun t => F.P t x) (-(F.P s x^2*B x*F.j s)) s := by
  have hp := ((hf.frozen_at (Ioo_subset_Icc_self hv)).1 _ hx).ne'
  refine ((hasDerivAt_const s (1:ℝ)).div
    (((hf.shift_rate hv).const_add (F.u x)).const_mul (B x)) hp).congr_deriv ?_
  simp only [Shape.P,div_pow]
  ring

end Twin

end PeriodicFronts
