module
public import Solutions.BackCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform negative charge of at most four twenty-fifths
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

theorem complementary (hv : 0 < v) (hd : 0 < δ) (hq : 1 ≤ a * (v+522/1000*δ))
    (he : a * δ * b = a*v * (a*δ - 1 + a*v)) (ha : 0 < a) :
    (1-b)*(1+522/1000*(δ/v)) ≤ 522/1000*(1+δ/v) := by
  have hh : b*δ = v*(a*δ - 1 + a*v) := by
    apply mul_left_cancel₀ ha.ne'
    linarith only [he]
  field_simp
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_left hq (mul_pos hv (add_pos hv hd)).le,
    congrArg (fun z => z * (v+522/1000*δ)) hh]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem complement (hx : x ∈ openLevels) (hp : 0 < p) :
    let v := velocity f w x p
    (1-share f w v)*(1+522/1000*(Sweep.reach f/v)) ≤ 522/1000*(1+Sweep.reach f/v) := by
  have hh := mul_pos hp (B_pos hx)
  apply complementary (velocity_pos hf hw hx hp) (reach_pos hf) _
    (ShareBound.share_identity hf hw hx hp) hh
  linarith only [product_support hf hw hx hp,mul_pos hh (reach_pos hf)]

theorem back_uniform (hx : x ∈ openLevels) (hp : 0 < p) :
    let v := velocity f w x p
    back f w v (fun _ => 1) ≤ 4/25 * weight f w v := by
  let v := velocity f w x p
  have hv : 0 < v := velocity_pos hf hw hx hp
  have hu := div_pos (reach_pos hf) hv
  have hh := constant_test hu.le
  rw [mul_assoc (629/1000)] at hh
  have he := charge_test (a := 522/1000*(1+Sweep.reach f/v))
    (b := 4/25*(1+522/1000*(Sweep.reach f/v))) hf hw hv (by positivity) (by positivity) hh
  have ht := mul_le_mul_of_nonneg_right (complement hf hw hx hp)
    (early_pos (fun _ hs => (profile_unit hf hv hs).1) w)
  refine (back_charge hf hw hv).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < 1+522/1000*(Sweep.reach f/v) by positivity)
  dsimp only [v] at *
  linarith only [he,ht]

end BackDecay

end PeriodicFronts
