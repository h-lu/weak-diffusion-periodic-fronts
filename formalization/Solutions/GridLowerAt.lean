module
public import Solutions.GridLowerTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Evaluating the transfer bound at a pressure floor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}

theorem capacity_mono (hn : Near d) (hf : f.Valid d)
    (hq : 0 < q) (hh : q ≤ p) :
    capacity d f p*q^2 ≤ capacity d f q*p^2 := by
  have hp := hq.trans_le hh
  have he := mul_nonneg (sub_nonneg.mpr hh) (mul_pos (UpperPrice.reserve_pos hn hf)
    (mul_pos hp hq)).le
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hh 2)
    (half_pos (sub_pos.mpr (hf.level low_band).2)).le
  unfold capacity
  linarith only [he,hs]

theorem at_floor (hp : 0 < p) (hr : 0 ≤ r) (he : p^2*x*y^2 ≤ 4*r*u*t^2)
    (hh : u*q^2 ≤ v*p^2) : q^2*x*y^2 ≤ 4*r*v*t^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = (p^2*x*y^2)*q^2 := by ring
    _ ≤ (4*r*u*t^2)*q^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = (4*r*t^2)*(u*q^2) := by ring
    _ ≤ (4*r*t^2)*(v*p^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem lower_at (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (ho : TrialFlow.project d f w < center d f w)
    (hq : 0 < q) (hh : q ≤ TrialFlow.project d f w) :
    q^2*((1+f.z sLow)^3*coefficient d f w^2)*|TrialFlow.project d f w-center d f w|^2 ≤
      4*(1-f.z sLow)*min (capLength d) (capacity d f q)*(TrialFlow.trial d f w).No^2 := by
  obtain ⟨h₁,h₂⟩ := lower_transfer hn hf hw hr ho
  have hp := hq.trans_le hh
  have hl := sub_nonneg.mpr (hf.level low_band).2.le
  rcases le_total (capLength d) (capacity d f q) with ha|ha
  · rw [min_eq_left ha]
    exact at_floor hp hl h₁ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hh 2)
      (cap_spec hn).1.1.le)
  rw [min_eq_right ha]
  exact at_floor hp hl h₂ (capacity_mono hn hf hq hh)

end Grid

end PeriodicFronts
