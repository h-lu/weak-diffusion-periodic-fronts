module
public import Solutions.EdgeCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coercivity of the combined spatial flux at either sign of the displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {k M c v w b z j r a s H m : ℝ}

def factor (M : ℝ) := 1+4*M^2
def penalty (M : ℝ) := M^2 * (2+factor M)
def weight (k : ℝ) := k^2/10

theorem factor_pos (M : ℝ) : 0 < factor M := by unfold factor; positivity
theorem penalty_pos (hM : 0 < M) : 0 < penalty M := by
  unfold penalty
  have := factor_pos M
  positivity

theorem weight_pos (hk : 0 < k) : 0 < weight k := by unfold weight; positivity

theorem coercive (hk : 0 < k) (hv : v ∈ Icc k M) (hc : c ∈ Icc k M)
    (hs : |s| ≤ 1) (hy : |y| ≤ 1) (r j : ℝ) :
    -v^2*(r+2*y*j)*r - ((factor M-s)/c)*v*j^2 ≤ -weight k*(|r|+2*|j|)^2 := by
  have h₁ := hk.trans_le hv.1
  have h₂ := hk.trans_le hc.1
  have h₃ : 4*v ≤ (factor M-s)/c := by
    rw [le_div_iff₀ h₂,factor]
    have h := mul_le_mul hv.2 hc.2 h₂.le (h₁.trans_le hv.2).le
    linarith only [h,(abs_le.mp hs).2]
  have h₄ : (r^2+j^2)/2 ≤ (r+2*y*j)*r + 4*j^2 := by
    have he : y^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith only [sq_nonneg (r+2*y*j),sq_nonneg j,
      mul_nonneg (sub_nonneg.mpr he) (sq_nonneg j)]
  have h₅ : (|r|+2*|j|)^2 ≤ 5*(r^2+j^2) := by
    nlinarith only [sq_nonneg (2*|r|-|j|),sq_abs r,sq_abs j]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg h₁.le (sq_nonneg j)),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg v),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hv.1 2)
      (add_nonneg (sq_nonneg r) (sq_nonneg j)),mul_le_mul_of_nonneg_left h₅ (sq_nonneg k)]

theorem defect_bound (hM : 0 < M) (hb : 0 ≤ b) (hz : |z| ≤ M)
    (hy : |y| ≤ 1) (hr : |r| ≤ M) (hj : |j| ≤ M) :
    b*z*(2*y*r-factor M*j) ≤ penalty M*b := by
  have ha := factor_pos M
  have h₁ : |2*y*r-factor M*j| ≤ (2+factor M)*M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos ha,add_mul]
    have h2 : 2*|y| ≤ 2 := by simpa using mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)
    exact add_le_add (mul_le_mul h2 hr (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_left hj ha.le)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hz hb) h₁ (abs_nonneg _)
    (mul_nonneg hb hM.le)).trans_eq (by unfold penalty; ring)

theorem primitive_product (hk : 0 < k) (hm : 0 ≤ m) (hy : |y| ≤ 1)
    (ha : 0 < a) (hh : a*|H| ≤ weight k*m) (r j : ℝ) :
    -weight k*(|r|+2*|j|)^2 + a*H*(r+2*y*j) ≤
      weight k*m*(m-(|r|+2*|j|)) := by
  have h₁ : |r+2*y*j| ≤ |r|+2*|j| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2*|y| ≤ 2 := by simpa using mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h₂ : a*H*(r+2*y*j) ≤ weight k*m*(|r|+2*|j|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ha]
    exact mul_le_mul hh h₁ (abs_nonneg _) (mul_nonneg (weight_pos hk).le hm)
  linarith only [h₂,mul_nonneg (weight_pos hk).le (sq_nonneg (m-(|r|+2*|j|)))]

/-- The two terms with nonzero time average control both signs of c X - ξ.
Here z denotes the primitive of the oscillatory drift and w the initial slope. -/
theorem energy_bound (hk : 0 < k) (hM : 0 < M) (hv : v ∈ Icc k M) (hc : c ∈ Icc k M)
    (hs : |s| ≤ 1) (hy : |y| ≤ 1) (hb : 0 ≤ b) (hz : |z| ≤ M)
    (hr : |r| ≤ M) (hj : |j| ≤ M) (hp : v*(j+c) = 1)
    (hm : 0 ≤ m) (hh : factor M*|H| ≤ weight k*m) (w r' : ℝ) :
    (-v^2*(r+2*y*j)+2*y*b*z)*r + (v-b*z)*r' +
      factor M*((v-b*z-w)*j+H*(r+2*y*j)) + s*(c*v-1) - penalty M*b ≤
    (v-b*z)*r' + ((factor M-s)/c-factor M*w)*j +
      weight k*m*(m-(|r|+2*|j|)) := by
  have hq : c*v-1 = -v*j := by linarith only [hp]
  have hw : ((factor M-s)/c)*v*j^2 = ((factor M-s)/c)*j-(factor M-s)*v*j := by
    have he := congrArg (fun u => (factor M-s)*j*u) hp
    have hc' := hk.trans_le hc.1
    field_simp
    linarith only [he]
  have h₁ := coercive hk hv hc hs hy r j
  rw [hw] at h₁
  rw [hq]
  linarith only [h₁,defect_bound hM hb hz hy hr hj,
    primitive_product hk hm hy (factor_pos M) hh r j]

end Edge
end PeriodicFronts
