module
public import Solutions.PassActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Damping when two physical times have the same field
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

/-- The observation gap is damped relative to the local fast denominator. -/
theorem pre_sign (hv : m ≤ v)
    (hL : 0 < L) (h₁ : 2*C*L ≤ m) (h₂ : 2*C*L*M ≤ m*|z|)
    (hw : |w| ≤ C*(|z|+M)) : z*(w-v*(z/L)) ≤ 0 := by
  have he : z*w ≤ |z| *(C*(|z|+M)) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_right he hL.le
  have hu := mul_le_mul_of_nonneg_left h₂ (abs_nonneg z)
  have hl := mul_le_mul_of_nonneg_right h₁ (sq_nonneg z)
  have hd := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
  have ha := congrArg (fun x : ℝ => x*m) (sq_abs z)
  have hb := congrArg (fun x : ℝ => x*(C*L)) (sq_abs z)
  simp only [sq] at ha hb
  apply nonpos_of_mul_nonpos_left _ hL
  rw [mul_assoc,sub_mul,mul_assoc,div_mul_cancel₀ _ hL.ne']
  linarith only [hh,hu,hl,hd,ha,hb]

def preC (m C : ℝ) := 4*exitC m C/lo m + 400*C/(m*lo m)

theorem preC_pos (hm : 0 < m) (hC : 0 < C) : 0 < preC m C := by
  have := lo_pos hm
  have := exitC_pos hm hC
  unfold preC
  positivity

theorem pre_start (hm : 0 < m) (hC : 0 < C) (hN : 0 ≤ N) (hη : 0 < η)
    (hL : lo m*η/2 ≤ L) : 2*exitC m C*η*N ≤ preC m C*L*N := by
  have hp := lo_pos hm
  have hh := (mul_pos hp hη)
  apply mul_le_mul_of_nonneg_right _ hN
  have he : 4*exitC m C/lo m ≤ preC m C := le_add_of_nonneg_right (by positivity)
  apply le_trans _ (mul_le_mul he hL (by positivity) (preC_pos hm hC).le)
  exact le_of_eq (by field_simp; ring)

theorem pre_large (hm : 0 < m) (hC : 0 < C) (hM : 0 ≤ M) (hN : M ≤ N) (hr : 0 < r)
    (hL : lo m*L ≤ 200*r) (hz : preC m C*r*N ≤ |z|) :
    2*C*L*M ≤ m*|z| := by
  have hp := lo_pos hm
  have hE := exitC_pos hm hC
  have hh : 400*C/(m*lo m) ≤ preC m C := le_add_of_nonneg_left (by positivity)
  have ha := (mul_le_mul (mul_le_mul_of_nonneg_right hh hr.le) hN hM
    (mul_pos (preC_pos hm hC) hr).le).trans hz
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ha
  apply le_of_mul_le_mul_right _ hp
  linarith only [ha,mul_le_mul_of_nonneg_right hL (mul_nonneg hC.le hM)]

end Passage

end PeriodicFronts
