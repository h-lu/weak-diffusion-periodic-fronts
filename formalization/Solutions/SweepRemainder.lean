module
public import Solutions.SweepJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic bound on the logarithmic excess of a partial interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def blend (x l : ℝ) := 1-x+x*exp l
def bias (x l : ℝ) := log (blend x l) - x*l
def tiltAt (x l : ℝ) := x*exp l / blend x l

theorem grows {F J : ℝ → ℝ} (hd : ∀ l, HasDerivAt F (J l) l)
    (hn : ∀ l, 0 ≤ l → 0 ≤ J l) (hl : 0 ≤ l) : F 0 ≤ F l := by
  have hh : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact hn x (interior_subset hx)
  exact hh self_mem_Ici hl hl

theorem exp_part (x l : ℝ) :
    HasDerivAt (fun r => x*exp r) (x*exp l) l := (hasDerivAt_exp l).const_mul _

theorem blend_rate (x l : ℝ) :
    HasDerivAt (blend x) (x*exp l) l := (exp_part x l).const_add _

variable (hx : x ∈ Icc (0:ℝ) 1)
include hx

theorem blend_pos (l : ℝ) : 0 < blend x l := by
  rcases hx.2.eq_or_lt with he|he
  · rw [he,blend,sub_self,zero_add,one_mul]; exact exp_pos _
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr he) (mul_nonneg hx.1 (exp_pos _).le)

theorem bias_rate (l : ℝ) : HasDerivAt (bias x) (tiltAt x l - x) l := by
  refine (((blend_rate x l).log (blend_pos hx l).ne').fun_sub
    ((hasDerivAt_id' l).const_mul x)).congr_deriv ?_
  rw [mul_one]; rfl

theorem tilt_rate (l : ℝ) : HasDerivAt (tiltAt x) (tiltAt x l*(1-tiltAt x l)) l := by
  have he := blend_pos hx l
  refine ((exp_part x l).fun_div (blend_rate x l) he.ne').congr_deriv ?_
  rw [tiltAt]
  field_simp

theorem bias_nonneg (hl : 0 ≤ l) : 0 ≤ bias x l := by
  have he := grows (bias_rate hx) (fun r hr => ?_) hl
  · simpa [bias,blend] using he
  rw [sub_nonneg,tiltAt,le_div_iff₀ (blend_pos hx r),blend]
  linarith only [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr))]

theorem bias_linear (hl : 0 ≤ l) : bias x l ≤ (1-x)*l := by
  have ha : blend x l ≤ exp l := by
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hl))]
  have he := Real.log_le_log (blend_pos hx l) ha
  rw [log_exp] at he
  unfold bias
  linarith only [he]

theorem tilt_le (hl : 0 ≤ l) : tiltAt x l - x ≤ l/4 := by
  have he := grows (fun r => (((hasDerivAt_id' r).div_const 4).fun_sub (tilt_rate hx r)))
    (fun r _ => by linarith only [sq_nonneg (tiltAt x r - 1/2)]) hl
  simp [tiltAt,blend] at he
  unfold tiltAt blend
  linarith only [he]

theorem bias_quad (hl : 0 ≤ l) : bias x l ≤ l^2/8 := by
  have he := grows (fun r => ((((hasDerivAt_id' r).fun_pow 2).div_const 8).fun_sub
    (bias_rate hx r))) (fun r hr => by norm_num; linarith only [tilt_le hx hr]) hl
  simpa [bias,blend] using he

end Sweep

end PeriodicFronts
