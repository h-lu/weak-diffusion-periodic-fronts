module
public import Solutions.LateFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Combining the augmented positive charge and the negative one
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Cubic ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}
variable {J : ℝ}

open RationalResponse
variable (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
include hf hv hc

theorem double (h : Limits F a H 0) (h' : Limits (fun s => -F s) b H 0)
    (hplus : supplement w F c ≤ a*H) (_hminus : -supplement w F c ≤ b*H)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ha : a^2+b^2 ≤ T^2)
    (hx : 0 ≤ x) (hs : x*poly x^2 ≤ Sweep.reach f/v) (he : share f w v ≤ major x) :
    augmented f w v c F - back f w v F ≤ 14/25*RationalResponse.factor x x*T*H*weight f w v := by
  have hw := hc.speed
  have h₁ := back_control hf hv hw h' hH
  rw [back_negative] at h₁
  have h₂ := (augment_bound hf hv hc h hplus).trans (mul_le_mul_of_nonneg_left (front_bound hf hv hc hx hs)
    (mul_nonneg h.pos hH))
  have hu := RationalResponse.joint hx (share_bounds hf hw hv).1 he (ratio_bound hf hv hw hs)
  have hi := coupled_bound hT (mul_nonneg (by norm_num) (factor_pos hx hx).le) ha hu
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hH)
    (weight_pos hf hw hv).le]

theorem double_abs (h : Limits F a H 0) (h' : Limits (fun s => -F s) b H 0)
    (hplus : supplement w F c ≤ a*H) (hminus : -supplement w F c ≤ b*H)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ha : a^2+b^2 ≤ T^2)
    (hx : 0 ≤ x) (hs : x*poly x^2 ≤ Sweep.reach f/v) (he : share f w v ≤ major x) :
    |augmented f w v c F - back f w v F| ≤ 14/25*RationalResponse.factor x x*T*H*weight f w v := by
  refine abs_le'.mpr ⟨double hf hv hc h h' hplus hminus hH hT ha hx hs he,?_⟩
  have hi := double hf hv hc h' (by simpa only [neg_neg] using h)
    (by rw [neg_supplement]; exact hminus)
    (by rw [neg_supplement,neg_neg]; exact hplus) hH hT
    ((add_comm _ _).le.trans ha) hx hs he
  rw [neg_augment,back_negative] at hi
  linarith only [hi]

end LateTrace

end PeriodicFronts
