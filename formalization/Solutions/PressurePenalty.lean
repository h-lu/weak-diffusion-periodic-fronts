module
public import Solutions.FutureControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted maxima of simultaneous pressure differences
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C e w M T : ℝ}

def arcWeight (x : ℝ) := √(B x)

theorem arcWeight_cont : Continuous arcWeight := B_cont.sqrt

theorem arcWeight_pos (hx : x ∈ openLevels) : 0 < arcWeight x := Real.sqrt_pos.mpr (B_pos hx)

theorem arcWeight_sq (hx : x ∈ openLevels) : (arcWeight x)^2 = B x :=
  Real.sq_sqrt (B_pos hx).le

theorem arcWeight_le (x : ℝ) : arcWeight x ≤ 1 :=
  (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using B_le_one x⟩)

theorem arcWeight_deriv (hx : x ∈ openLevels) :
    HasDerivAt arcWeight (-x/arcWeight x) x := by
  refine (((Real.hasDerivAt_sqrt (B_pos hx).ne').comp x (B_deriv x))).congr_deriv ?_
  unfold arcWeight
  ring

theorem arcWeight_second (hx : x ∈ openLevels) :
    HasDerivAt (fun z => -z/arcWeight z) (-1/(arcWeight x)^3) x := by
  have hw := arcWeight_pos hx
  refine ((hasDerivAt_id' x).neg.fun_div (arcWeight_deriv hx) hw.ne').congr_deriv ?_
  have hb : (arcWeight x)^2 = 1-x^2 := arcWeight_sq hx
  simp only [Pi.neg_apply]
  field_simp
  linarith only [hb]

def penalized (e w : ℝ) (p : X d) (y : ℝ) := e*pressureRatio p y - w/arcWeight y

theorem penalized_identity (p : X d) (e w M : ℝ) (hy : y ∈ openLevels) :
    e*stateP p y - (M*B y + w*arcWeight y) = (penalized e w p y - M)*B y := by
  have hb := B_pos hy
  have hw := arcWeight_pos hy
  unfold penalized pressureRatio
  field_simp
  linear_combination -w * arcWeight_sq hy

theorem penalized_bound (hw : 0 < w)
    (hm : ∀ z ∈ openLevels, penalized e w p z ≤ penalized e w p y) :
    pressureUpper p e w (penalized e w p y) := by
  intro z hz
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm z hz)) (B_pos hz).le
  rw [← penalized_identity _ _ _ _ hz] at h₁
  exact (sub_nonpos.mp h₁).trans
    (add_le_add_right (mul_le_of_le_one_right hw.le (arcWeight_le z)) _)

theorem penalized_contact (hd : ContDiffAt ℝ ∞ (stateP p) y) (hy : y ∈ openLevels)
    (hm : ∀ z ∈ openLevels, penalized e w p z ≤ penalized e w p y) :
    e*deriv (deriv (stateP p)) y ≤ -2*penalized e w p y - w/(arcWeight y)^3 := by
  let M := penalized e w p y
  have ht : IsLocalMax (fun z => e*stateP p z - (M*B z + w*arcWeight z)) y := by
    apply Eventually.mono (isOpen_Ioo.mem_nhds hy)
    intro z hz
    dsimp only
    rw [penalized_identity _ _ _ _ hz,penalized_identity _ _ _ _ hy,
      show penalized e w p y - M = 0 from sub_self _,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm z hz)) (B_pos hz).le
  refine curvature_at_contact hd ht (u := fun z => M*(-2*z) + w*(-z/arcWeight z)) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact ((B_deriv z).const_mul M).fun_add ((arcWeight_deriv hz).const_mul w)
  refine ((((hasDerivAt_id' y).const_mul (-2)).const_mul M).fun_add
    ((arcWeight_second hy).const_mul w)).congr_deriv ?_
  unfold M
  ring

theorem Invariant.penalized_cont (h : Invariant ε η K) (e w : ℝ) :
    ContinuousOn (Function.uncurry (penalized e w)) (K ×ˢ openLevels) := by
  have hv := h.stateP_cont.mono (prod_mono Subset.rfl (subset_univ openLevels))
  exact (continuousOn_const.mul (hv.div (B_cont.comp continuous_snd).continuousOn
    (fun _ hz => (B_pos hz.2).ne'))).sub
    (continuousOn_const.div (arcWeight_cont.comp continuous_snd).continuousOn
      (fun _ hz => (arcWeight_pos hz.2).ne'))

end PeriodicFronts

