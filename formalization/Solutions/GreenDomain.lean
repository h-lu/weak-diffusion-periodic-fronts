module
public import Solutions.GreenInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted endpoint traces for the generator domain and the square class
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

theorem size_one (hx : x ∈ levels) : 1 ≤ size x :=
  one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hx.2)
    (sub_le_self _ hx.1) (by norm_num : (-1:ℝ)/4 ≤ 0)

theorem size_le_square (hx : x ∈ levels) : size x ≤ size x ^ 2 :=
  (le_mul_of_one_le_right (size_pos hx).le (size_one hx)).trans_eq (sq _).symm

theorem integrable_by_square (hc : ContinuousOn f levels)
    (hb : ∀ x ∈ levels, |f x| ≤ C*size x^2) : IntegrableOn f levels := by
  refine (size_sq_integrable.const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

theorem vanish_by_square (hb : ∀ x ∈ levels, |f x| ≤ C*size x^2) :
    Tendsto (fun x => (1-x)*f x) (𝓝[<] 1) (𝓝 0) := by
  have hl := size_sq_limit.const_mul C
  rw [mul_zero] at hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
  exact (mul_le_mul_of_nonneg_left (hb x hx) (sub_nonneg.mpr hx.2.le)).trans_eq (by ring)

theorem from_bounds {D M : ℝ} (hs : Smooth f) (h0 : flux f 0 = 0)
    (hf : ∀ x ∈ levels, |f x| ≤ C*size x^2)
    (hd : ∀ x ∈ levels, |flux f x| ≤ D*size x^2)
    (hm : ∀ x ∈ levels, (1-x)*|dual f x| ≤ M*size x^2) : Domain f := by
  refine ⟨hs,h0,?_,?_⟩
  · refine integrable_by_square (C := M)
      ((continuousOn_const.sub continuousOn_id).mul hs.dual_cont) (fun x hx => ?_)
    rw [abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
    exact hm x hx
  have hh (x : ℝ) (hx : x ∈ levels) : |(1+x)*f x| ≤ (2*C)*size x^2 := by
    have ha : 0 < 1+x := by linarith only [hx.1]
    rw [abs_mul,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_right (show 1+x ≤ 2 by linarith only [hx.2])
      (abs_nonneg (f x))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x hx) (by norm_num)
  have hv := (vanish_by_square hd).add (vanish_by_square (f := fun x => (1+x)*f x) hh)
  rw [zero_add] at hv
  exact hv.congr (fun x => by rw [terminal,weighted,B_split,mul_assoc])

theorem Slice.domain (hs : Slice h g C) : Domain h := by
  have hc := hs.pos
  refine from_bounds (C := 11*C) (D := 8*C) (M := C) hs.regular hs.zero_flux
    (fun x hx => (hs.height hx).trans ?_) (fun x hx => (hs.flux_bound hx).trans ?_)
    (fun x hx => (hs.dual_bound hx).trans ?_)
  all_goals exact mul_le_mul_of_nonneg_left (size_le_square hx) (by positivity)

def square (f : ℝ → ℝ) (x : ℝ) := f x ^ 2

theorem Smooth.square (hf : Smooth f) : Smooth (Green.square f) :=
  fun x hx => (hf x hx).pow 2

theorem Smooth.first_square (hf : Smooth f) (hx : x ∈ levels) :
    deriv (Green.square f) x = 2*f x*deriv f x := by
  have h : HasDerivAt (Green.square f) (2*f x*deriv f x) x :=
    ((hf.d hx).fun_pow 2).congr_deriv (by norm_num <;> ring)
  exact h.deriv

theorem Smooth.second_square (hf : Smooth f) (hx : x ∈ levels) :
    deriv (deriv (Green.square f)) x =
      2*deriv f x ^ 2 + 2*f x*deriv (deriv f) x := by
  have he : deriv (Green.square f) =ᶠ[𝓝 x] fun y => 2*f y*deriv f y := by
    have hh : ContDiffAt ℝ 1 f x := (hf x hx).of_le (by simp)
    filter_upwards [hh.eventually (by simp)] with y hy
    have hd : HasDerivAt (Green.square f) (2*f y*deriv f y) y :=
      (((hy.differentiableAt one_ne_zero).hasDerivAt).fun_pow 2).congr_deriv
        (by norm_num <;> ring)
    exact hd.deriv
  rw [he.deriv_eq,(((hf.d hx).const_mul 2).fun_mul (hf.diff.d hx)).deriv]
  ring

theorem Smooth.flux_square (hf : Smooth f) (hx : x ∈ levels) :
    flux (Green.square f) x = -2*x*f x^2 + 2*f x*(B x*deriv f x) := by
  rw [flux,hf.first_square hx,Green.square]
  ring

theorem Smooth.dual_square (hf : Smooth f) (hx : x ∈ levels) :
    dual (Green.square f) x =
      2*f x*dual f x - f x ^ 2 - B x * deriv f x ^ 2 := by
  rw [dual,hf.first_square hx,hf.second_square hx,Green.square,dual]
  ring

end Green
end PeriodicFronts
