module
public import Solutions.BackPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using the same variation in the numerator and the denominator
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem recover (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ u) (hm : 629/1000 ≤ m+u)
    (hd : u^2 * H ≤ (105/1000)^2)
    (ht : (105/1000*(a+b))^2 ≤ (629/1000*b)^2 * H) :
    a*u ≤ b*m := by
  have he : 105/1000*(a+b)*u ≤ 105/1000*(629/1000*b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ u,mul_pow (105/1000) (629/1000*b)]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg u),
      mul_le_mul_of_nonneg_left hd (sq_nonneg (629/1000*b))]
  linarith only [he,mul_le_mul_of_nonneg_left hm hb]

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem charge_test (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : (105/1000*(a+b))^2 ≤ (629/1000*b)^2 * (1+4/125*(Sweep.reach f/v))) :
    a * early w (Sweep.profile f v) ≤ b * weight f w v := by
  apply recover ha hb (early_pos (fun _ hs => (profile_unit hf hv hs).1) w) _
    (early_square hf hw hv) ht
  rw [weight_eq hf hw hv]
  linarith only [(W_ends hw).1.1,late_pos (fun _ hs => (profile_unit hf hv hs).1) w]

theorem back_charge :
    back f w v (fun _ => 1) ≤ (1-share f w v)*early w (Sweep.profile f v) := by
  simp only [back,mul_one]
  exact early_mono hw (bad_cont hf hv w) (Sweep.profile_cont hf hv)
    (fun _ hs => bad_le hf hw hv hs)

omit hf hw hv in
theorem back_positive : 0 ≤ back f w v (fun _ => 1) := by
  simp only [back,mul_one]
  exact early_pos (fun _ _ => le_max_right _ _) _

end BackDecay

end PeriodicFronts
