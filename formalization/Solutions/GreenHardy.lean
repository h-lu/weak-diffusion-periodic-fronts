module
public import Solutions.GreenSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The Hardy estimate at the unbounded end, with the constant four
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

def endSlope (f : ℝ → ℝ) (x : ℝ) := (1-x) * deriv f x

def hardyTerm (f : ℝ → ℝ) (x : ℝ) :=
  -square f x + 2 * f x * endSlope f x

theorem Smooth.hardy_deriv (hf : Smooth f) (hx : x ∈ levels) :
    HasDerivAt (fun t => (1-t)*Green.square f t) (hardyTerm f x) x := by
  refine (((hasDerivAt_id' x).const_sub 1).fun_mul (hf.square.d hx)).congr_deriv ?_
  rw [hf.first_square hx,hardyTerm,endSlope]
  ring

theorem scalar_hardy (x y : ℝ) :
    |-x^2 + 2*x*y| ≤ 2*x^2 + y^2 ∧
      2*(-x^2 + 2*x*y) ≤ 4*y^2 - x^2 := by
  constructor
  · rw [abs_le]
    constructor <;> linarith only [sq_nonneg x,sq_nonneg (x-y),sq_nonneg (x+y)]
  linarith only [sq_nonneg (x-2*y)]

namespace Slice
variable (hs : Slice h g C)
include hs

theorem endSlope_sq (hx : x ∈ levels) :
    endSlope h x ^ 2 ≤ 900*C^2*size x^2 := by
  have he : |endSlope h x| ≤ |B x * deriv h x| := by
    rw [endSlope,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hx.2),
      abs_of_pos (B_pos (levels_open hx))]
    exact mul_le_mul_of_nonneg_right (B_lower hx) (abs_nonneg _)
  have ha := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at ha
  exact ha.trans (hs.gradient_sq hx)

theorem square_integrable : IntegrableOn (square h) levels := by
  refine integrable_by_square (C := 121*C^2) hs.regular.square.cont (fun x hx => ?_)
  rw [square,abs_of_nonneg (sq_nonneg _)]
  exact hs.height_sq hx

theorem endSlope_integrable : IntegrableOn (square (endSlope h)) levels := by
  have hc : ContinuousOn (endSlope h) levels :=
    (continuousOn_const.sub continuousOn_id).mul hs.regular.diff.cont
  refine integrable_by_square (C := 900*C^2) (hc.pow 2) (fun x hx => ?_)
  rw [square,abs_of_nonneg (sq_nonneg _)]
  exact hs.endSlope_sq hx

theorem hardy_integrable : IntegrableOn (hardyTerm h) levels := by
  have hc : ContinuousOn (endSlope h) levels :=
    (continuousOn_const.sub continuousOn_id).mul hs.regular.diff.cont
  have hh := hs.regular.cont
  refine integrable_by_square (C := 1142*C^2)
    (hs.regular.square.cont.neg.add ((continuousOn_const.mul hh).mul hc)) (fun x hx => ?_)
  unfold hardyTerm square
  exact (scalar_hardy (h x) (endSlope h x)).1.trans
    (by linarith only [hs.height_sq hx,hs.endSlope_sq hx])

theorem hardy_zero (h₀ : h 0 = 0) : (∫ x in levels, hardyTerm h x) = 0 := by
  have hd := hs.regular.hardy_deriv zero_level
  have ha := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hb : Tendsto (fun x => (1-x)*square h x) (𝓝[<] 1) (𝓝 0) := by
    refine vanish_by_square (C := 121*C^2) (fun x hx => ?_)
    rw [square,abs_of_nonneg (sq_nonneg _)]
    exact hs.height_sq hx
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hx => hs.regular.hardy_deriv (Ioo_subset_Ico_self hx))
    ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr hs.hardy_integrable) ha hb
  rw [levels,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,he]
  simp [square,h₀]

theorem hardy (h₀ : h 0 = 0) :
    (∫ x in levels, h x ^ 2) ≤ 4*∫ x in levels, ((1-x)*deriv h x)^2 := by
  have hi := hs.endSlope_integrable.const_mul (4:ℝ)
  have he := setIntegral_mono_on (hs.hardy_integrable.const_mul (2:ℝ))
    (hi.sub hs.square_integrable) measurableSet_Ico
    (fun x _ => (scalar_hardy (h x) (endSlope h x)).2)
  change (∫ x in levels, 2*hardyTerm h x) ≤
    ∫ x in levels, 4*square (endSlope h) x - square h x at he
  rw [integral_const_mul,hs.hardy_zero h₀,integral_sub hi hs.square_integrable,
    integral_const_mul,mul_zero] at he
  exact sub_nonneg.mp he

end Slice

end Green
end PeriodicFronts
