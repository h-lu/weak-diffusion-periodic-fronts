module
public import Solutions.LimitBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Curvature at a penalized contact, including the centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

def test (δ M : ℝ) (f g : Shape) (x : ℝ) :=
  -2 * (anchored (anchored f.evenSlope) x - anchored (anchored g.evenSlope) x)
    - (M * B x + δ * arcWeight x)

def testSlope (δ M : ℝ) (f g : Shape) (x : ℝ) :=
  -2 * (anchored f.evenSlope x - anchored g.evenSlope x)
    - (M * (-2*x) + δ * (-x/arcWeight x))

theorem test_identity (hf : f.Valid d) (hg : g.Valid d) (hx : x ∈ openLevels) :
    test δ M f g x = (below δ f g x - M) * B x := by
  have ha := arcWeight_pos hx
  rw [test,← hf.anchored_profile hx,← hg.anchored_profile hx,below,← arcWeight_sq hx]
  field_simp
  <;> ring

theorem test_deriv (hf : f.Valid d) (hg : g.Valid d) (hx : x ∈ openLevels) :
    HasDerivAt (test δ M f g) (testSlope δ M f g x) x :=
  (((level_primitive_deriv (primitive_cont hf.slope_cont) hx).fun_sub
    (level_primitive_deriv (primitive_cont hg.slope_cont) hx)).const_mul (-2)).fun_sub
      (((B_deriv x).const_mul M).fun_add ((arcWeight_deriv hx).const_mul δ))

theorem test_second (hf : f.Valid d) (hg : g.Valid d) (hx : x ∈ levels) :
    HasDerivAt (testSlope δ M f g)
      (-2 * (f.u x-g.u x) + 2*M + δ/(arcWeight x)^3) x := by
  have ho := levels_open hx
  refine ((((level_primitive_deriv hf.slope_cont ho).fun_sub
    (level_primitive_deriv hg.slope_cont ho)).const_mul (-2)).fun_sub
      ((((hasDerivAt_id' x).const_mul (-2)).const_mul M).fun_add
        ((arcWeight_second ho).const_mul δ))).congr_deriv ?_
  rw [f.evenSlope_eq hx,g.evenSlope_eq hx]
  ring

def Peak (δ : ℝ) (f g : Shape) (x : ℝ) : Prop :=
  x ∈ levels ∧ ∀ y ∈ levels, below δ f g y ≤ below δ f g x

namespace Peak

variable (hm : Peak δ f g x)
include hm

theorem from_zero : -δ ≤ below δ f g x :=
  (below_zero δ f g).symm.le.trans (hm.2 0 zero_level)

theorem contact (hf : f.Valid d) (hg : g.Valid d) :
    IsLocalMax (test δ (below δ f g x) f g) x := by
  have ho := levels_open hm.1
  filter_upwards [isOpen_Ioo.mem_nhds ho] with y hy
  have he := hm.2 |y| ⟨abs_nonneg _,abs_lt.mpr hy⟩
  have hw : arcWeight |y| = arcWeight y := by simp [arcWeight,B]
  rw [below,f.M_abs,g.M_abs,hw] at he
  rw [test_identity hf hg hy,test_identity hf hg ho,sub_self,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (B_pos hy).le

theorem curvature (hf : f.Valid d) (hg : g.Valid d) :
    below δ f g x * B x + δ / (2*arcWeight x) ≤ B x * (f.u x - g.u x) := by
  have ho := levels_open hm.1
  have ht := spatial_max_sign (hm.contact hf hg)
    ((isOpen_Ioo.eventually_mem ho).mono fun _ hy => test_deriv hf hg hy)
    (test_second hf hg hm.1)
  have he : B x * (δ/(arcWeight x)^3) = 2*(δ/(2*arcWeight x)) := by
    have hp := arcWeight_pos ho
    rw [← arcWeight_sq ho]
    field_simp
  linarith only [mul_nonpos_of_nonneg_of_nonpos (B_pos ho).le ht.2,he]

theorem coarse (hf : f.Valid d) (hg : g.Valid d) (hδ : 0 < δ) :
    -δ ≤ B x * (f.u x - g.u x) := by
  have hb := B_pos (levels_open hm.1)
  have ha := arcWeight_pos (levels_open hm.1)
  apply le_trans _ (hm.curvature hf hg)
  linarith only [mul_le_mul_of_nonneg_right hm.from_zero hb.le,
    mul_le_mul_of_nonneg_left (B_le_one x) hδ.le,
    div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 2) ha)]

/-- A fixed multiple of the penalty can force any desired separation
of the two normalized velocities. -/
theorem separate (hf : f.Valid d) (hg : g.Valid d) (hδ : 0 < δ)
    (ha : 0 < a) (ht : (4*a^3)*δ ≤ below δ f g x) :
    a*δ ≤ B x * (f.u x - g.u x) := by
  apply le_trans _ (hm.curvature hf hg)
  have hb := B_pos (levels_open hm.1)
  have hc := arcWeight_pos (levels_open hm.1)
  have hu := mul_le_mul_of_nonneg_right ht hb.le
  rcases le_total (2*a*arcWeight x) 1 with h|h
  · have he : a*δ ≤ δ/(2*arcWeight x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h hδ.le]
    exact he.trans (le_add_of_nonneg_left ((by positivity : 0 ≤ 4*a^3*δ*B x).trans hu))
  have he : 1 ≤ 4*a^2*B x := by
    rw [← arcWeight_sq (levels_open hm.1)]
    linarith only [pow_le_pow_left₀ zero_le_one h 2]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos ha hδ).le,hu,
    div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 2) hc)]

end Peak

end Entire

end PeriodicFronts
