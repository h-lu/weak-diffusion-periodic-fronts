module
public import Solutions.MixBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lyapunov powers for the two-point comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem power_zero (p : ℝ) : power p 0 = 1 := by simp [power,B]

theorem power_even (p x : ℝ) : power p |x| = power p x := by simp [power,B,sq_abs]

theorem power_smooth (p : ℝ) : Smooth (power p) :=
  B_smooth.rpow_const_of_ne (fun _ hx => (B_pos hx).ne')

theorem power_mono (hx : x ∈ openLevels) (h : α ≤ β) :
    power α x ≤ power β x :=
  Real.rpow_le_rpow_of_exponent_ge (B_pos hx) (B_le_one x) (neg_le_neg h)

theorem power_level (ha : 0 ≤ α) (hy : y ∈ openLevels) (h : B y ≤ B x) :
    power α x ≤ power α y :=
  Real.rpow_le_rpow_of_nonpos (B_pos hy) h (neg_nonpos.mpr ha)

theorem dx_power (p : ℝ) (hx : x ∈ openLevels) :
    dx (power p) x = 2*p*x*power p x := by
  have hb := B_pos hx
  rw [dx,show power p = fun y => B y ^ (-p) from rfl,
    ((B_deriv x).rpow_const (Or.inl hb.ne')).deriv,Real.rpow_sub_one hb.ne']
  field_simp

theorem dxx_power (p : ℝ) (hx : x ∈ openLevels) :
    dxx (power p) x = (2*p*B x + 4*p^2*x^2)*power p x := by
  have hc : Smooth (fun y : ℝ => 2*p*y) := contDiffOn_const.mul contDiffOn_id
  unfold dxx
  rw [dx_congr (g := fun y => 2*p*y*power p y) (fun _ hy => dx_power p hy) hx,
    dx_mul hc (power_smooth p) hx,dx_power p hx,
    dx_scale (g := fun y => y) contDiffOn_id hx,dx_id]
  ring

theorem operator_power (p : ℝ) (hx : x ∈ openLevels) :
    operator (power p) x = -(2*(1-p)*(B x+2*p*x^2))*power p x := by
  rw [operator,dxx_power p hx,dx_power p hx]
  ring

theorem factor_lower (ha : 0 < α) (hb : β < 1) (hp : p ∈ Icc α β)
    (hx : x ∈ openLevels) : 2*(1-β)*α ≤ 2*(1-p)*(B x+2*p*x^2) := by
  have hu := (hp.1.trans hp.2).trans hb.le
  have he : α ≤ B x+2*p*x^2 := by
    have hh := mul_le_mul_of_nonneg_right (show α ≤ 2*p by linarith only [ha,hp.1]) (sq_nonneg x)
    have hi := mul_le_mul_of_nonneg_right hu (B_pos hx).le
    unfold B at hi ⊢
    linarith only [hi,hh]
  exact mul_le_mul (by linarith only [hp.2]) he ha.le (by linarith only [hp.2,hb])

theorem operator_power_le (ha : 0 < α) (hb : β < 1) (hp : p ∈ Icc α β)
    (hx : x ∈ openLevels) : operator (power p) x ≤ -(2*(1-β)*α)*power p x := by
  rw [operator_power p hx]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (factor_lower ha hb hp hx)) (power_pos p hx).le

end Mix

end PeriodicFronts
