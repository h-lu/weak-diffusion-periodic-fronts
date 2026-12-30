module
public import Solutions.ShortBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A peak obstruction with the two exact interval lengths
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow TraceCost CutCost Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem first_pair (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hr : Regular f w) (hz : f.z sLow ≤ 1/2) :
    let b := TrialFlow.trial d f w
    2*(b.first+b.second) ≤ 2*ceiling f*√(distance (f.z sLow))*b.Ni^2 := by
  obtain ⟨x,hx,he⟩ := (project_spec hf hw).1
  have h := second_size hn hf hw hr hx he
  have hc := (cap_spec hn).1.2
  have ht := hf.level low_band
  have hd := (diag_near_end ht (Ceiling.crossing_interior hn hf low_band).1 hx).trans
    (sub_le_self _ (Reset.distance_nonneg (shorter ht hx)))
  have hi : max (1-f.z sLow) (capLength d/2) = 1-f.z sLow :=
    max_eq_left (by linarith only [hz,hc])
  rw [hi] at h
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd)
      (mul_nonneg two_pos.le (ceiling_nonneg f))) (sub_nonneg.mpr ht.2.le))
    (sq_nonneg (TrialFlow.trial d f w).Ni)
  dsimp only
  linarith only [first_size hn hf hw hr,h.trans hu]

theorem obstruction (h : Recur.Peak d w G) (hz : (G 0).z sLow ≤ 1/2)
    (hk : 0 ≤ k) (hj : |project d (G 0) w - center d (G 0) w| ≤ k*(TrialFlow.trial d (G 0) w).No)
    (ht : tailNorm d (G 0) w ≤ t) (hc : ceiling (G 0) ≤ C)
    (hh : √(distance ((G 0).z sLow)) ≤ H) :
    (1-2*C*H)*EdgeGain.budget d ≤ (C*(k+t))^2 := by
  have hn := h.near
  have hf := h.occurs.1 0
  have hw := h.speed
  have hr := occurs_regular h.occurs hn.low hw 0
  have hu := Ni_nonneg d (G 0) w
  have hv := No_nonneg d (G 0) w
  have hp := ceiling_nonneg (G 0)
  have h₁ := first_pair hn hf hw hr hz
  have h₂ := (le_abs_self _).trans ((third_abs hn hf hw hr).trans
    (mul_le_mul_of_nonneg_right hj (mul_nonneg hp hu)))
  have hs := (tailNorm_nonneg _ _ _).trans ht
  have ha := WidthBound.necessary h (a := 2*C*H) (k := ceiling (G 0)*k) (by
    have hi := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hc two_pos.le) hh (sqrt_nonneg _)
        (mul_nonneg two_pos.le (hp.trans hc))) (sq_nonneg (TrialFlow.trial d (G 0) w).Ni)
    dsimp only at h₁ ⊢
    linarith only [h₁.trans hi,h₂]) ht
  rw [← mul_add] at ha
  exact ha.trans (pow_le_pow_left₀ (mul_nonneg hp (add_nonneg hk hs))
    (mul_le_mul_of_nonneg_right hc (add_nonneg hk hs)) 2)

end ShortCrossing

end PeriodicFronts
