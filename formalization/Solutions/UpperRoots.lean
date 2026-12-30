module
public import Solutions.UpperAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit reciprocal remainder in the shifted square root coordinate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def step (b p t : ℝ) := 2*√(p+b)*(√(p+b)-√(t+b))

def gamma (C b p : ℝ) := C/4 * (1 + b/(p+b) + 2*√(1/C+b)/√(p+b))

theorem gamma_pos (hC : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) :
    0 < gamma C b p := by unfold gamma; positivity

theorem step_order (hb : 0 ≤ b) (hp : 0 < p) (htp : t ≤ p) :
    0 ≤ step b p t := by
  have hh := sqrt_le_sqrt (add_le_add_left htp b)
  unfold step
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)

theorem shifted_terms (hb : 0 ≤ b) (hp : 0 < p) (ht : 0 < t) :
    let A := √(p+b)
    let D := √(t+b)
    p-t = (A-D)*(A+D) ∧ p-t = step b p t - (A-D)^2 := by
  dsimp only
  have he := sq_sqrt (add_nonneg hp.le hb)
  have hg := sq_sqrt (add_nonneg ht.le hb)
  unfold step
  constructor <;> linarith only [he,hg]

theorem sqrt_ratio (hC : 0 < C) (hb : 0 ≤ b) (ht : 1/C ≤ t) :
    √(t+b) ≤ C*t * √(1/C+b) := by
  have hh := (one_div_pos.mpr hC).trans_le ht
  have he : 1 ≤ C*t := by simpa only [mul_comm] using (div_le_iff₀ hC).mp ht
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ t+b),sq_sqrt (by positivity : 0 ≤ 1/C+b)]
  have hu : C*t*(1/C+b) = t + C*t*b := by field_simp
  rw [sq (C*t),mul_assoc,hu]
  have hl : t+b ≤ t+C*t*b := add_le_add le_rfl (le_mul_of_one_le_left hb he)
  exact hl.trans (le_mul_of_one_le_left (by positivity) he)

theorem step_coefficient (hC : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) (ht : 1/C ≤ t) :
    (√(p+b)+√(t+b))^2 - t ≤ gamma C b p * t * (2*√(p+b))^2 := by
  have hh := (one_div_pos.mpr hC).trans_le ht
  have he : 1 ≤ C*t := by simpa only [mul_comm] using (div_le_iff₀ hC).mp ht
  have ha := sqrt_pos.mpr (add_pos_of_pos_of_nonneg hp hb)
  have hv : gamma C b p * t * (2*√(p+b))^2 =
      C*t*((p+b)+b + 2*√(1/C+b)*√(p+b)) := by
    rw [gamma,← sq_sqrt (add_nonneg hp.le hb)]
    simp only [sqrt_sq (sqrt_nonneg _)]
    field_simp
    ring
  rw [hv,add_sq,sq_sqrt (add_nonneg hp.le hb),sq_sqrt (add_nonneg hh.le hb)]
  linarith only [mul_le_mul_of_nonneg_left (sqrt_ratio hC hb ht) ha.le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ p+b+b from by positivity)]

end UpperPrice

end PeriodicFronts
