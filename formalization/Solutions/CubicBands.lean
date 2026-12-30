module
public import Solutions.SpeedIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized observation and enclosures on both physical sheets
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

def width : ℝ := sHigh - sLow
def level (t : ℝ) := sLow + t * width
def W (w : ℝ → ℝ) (t : ℝ) := w (level t)

theorem width_pos : 0 < width := sub_pos.mpr band_order

@[simp] theorem level_zero : level 0 = sLow := by simp [level]
@[simp] theorem level_one : level 1 = sHigh := by unfold level width; ring

theorem level_deriv (t : ℝ) : HasDerivAt level width t := by
  exact (((hasDerivAt_id' t).mul_const width).const_add sLow).congr_deriv (one_mul width)

theorem level_inc : StrictMono level := by
  intro a b hab
  unfold level
  linarith only [mul_lt_mul_of_pos_right hab width_pos]

theorem level_mem (ht : t ∈ Icc (0:ℝ) 1) : level t ∈ band :=
  ⟨level_zero ▸ level_inc.monotone ht.1,level_one ▸ level_inc.monotone ht.2⟩

theorem level_in (ht : t ∈ Ioo (0:ℝ) 1) : level t ∈ Ioo sLow sHigh :=
  ⟨level_zero ▸ level_inc ht.1,level_one ▸ level_inc ht.2⟩

theorem level_eq (t : ℝ) : level t = 29/10 + (4*t-2)*(1/√10) := by
  rw [level,width,fold_values.1,fold_values.2.1]
  ring

theorem inv_bounds :
    316227766/1000000000 < 1/√10 ∧ 1/√10 < 316227767/1000000000 := by
  have hp : 0 < √10 := by positivity
  have hq : (1/√10)^2 = (1/10:ℝ) := by
    rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  constructor <;> nlinarith [inv_root.1]

theorem width_bounds : 126491106/100000000 < width ∧ width < 126491107/100000000 := by
  rw [width,fold_values.1,fold_values.2.1, show 2/√10 = 2*(1/√10) by ring]
  constructor <;> linarith [inv_bounds.1,inv_bounds.2]

theorem W_cont (hw : Speed w) : ContinuousOn (W w) (Icc 0 1) :=
  hw.2.1.comp (continuous_iff_continuousAt.mpr fun t =>
    (level_deriv t).continuousAt).continuousOn (fun _ ht => level_mem ht)

theorem W_deriv (hw : Speed w) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (W w) (deriv w (level t) * width) t :=
  (speed_interior hw (level_in ht)).comp t (level_deriv t)

def Box (m p : ℝ → ℝ) (t l u v r : ℝ) : Prop :=
  m (level t) ∈ Icc l u ∧ p (level t) ∈ Icc v r

theorem box_of_cubic {l u v r : ℝ} (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1)
    (hl : l ≤ eL) (hu : u ≤ eL) (hv : eR ≤ v) (hr : eR ≤ r)
    (hl' : level t ≤ R l) (hu' : R u ≤ level t)
    (hv' : level t ≤ R v) (hr' : R r ≤ level t) : Box m p t l u v r := by
  obtain ⟨hm,hL,hp,hR⟩ := h.2.2 _ (level_mem ht)
  exact ⟨⟨(R_left.le_iff_ge hL hl).mp (hm.trans_le hl'),
          (R_left.le_iff_ge hu hL).mp (hu'.trans_eq hm.symm)⟩,
         ⟨(R_right.le_iff_ge hR hv).mp (hp.trans_le hv'),
          (R_right.le_iff_ge hr hR).mp (hr'.trans_eq hp.symm)⟩⟩

theorem box_387 (h : Outer m p) :
    Box m p (387/1000) (-5821350/10000000) (-5821349/10000000)
      (5101488/10000000) (5101489/10000000) := by
  apply box_of_cubic h
  · constructor <;> norm_num
  all_goals
    first
    | unfold eL; linarith only [inv_root.2]
    | unfold eR; linarith only [inv_root.2]
    | rw [level_eq]; unfold R; linarith only [inv_bounds.1,inv_bounds.2]

theorem box_388 (h : Outer m p) :
    Box m p (388/1000) (-5823791/10000000) (-5823790/10000000)
      (5099614/10000000) (5099615/10000000) := by
  apply box_of_cubic h
  · constructor <;> norm_num
  all_goals
    first
    | unfold eL; linarith only [inv_root.2]
    | unfold eR; linarith only [inv_root.2]
    | rw [level_eq]; unfold R; linarith only [inv_bounds.1,inv_bounds.2]

theorem box_ends (h : Outer m p) :
    Box m p 0 (-3762278/10000000) (-3762277/10000000)
      (5724555/10000000) (5724556/10000000) ∧
    Box m p 1 (-6924556/10000000) (-6924555/10000000)
      (2562277/10000000) (2562278/10000000) := by
  obtain ⟨a,b,hh,ha,hb⟩ := scalar_outer
  have hm : m sLow = eL :=
    R_left.injOn (h.2.2 _ low_band).2.1 le_rfl (h.2.2 _ low_band).1
  have hp : p sHigh = eR :=
    R_right.injOn (h.2.2 _ high_band).2.2.2 le_rfl (h.2.2 _ high_band).2.2.1
  have hl := ((h.unique hh).1 high_band).trans ha
  have hr := ((h.unique hh).2 low_band).trans hb
  simp only [Box,level_zero,level_one,hm,hp,hl,hr,eL,eR,mem_Icc,
    show 2/√10 = 2*(1/√10) by ring]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;>
    linarith only [inv_bounds.1,inv_bounds.2]

end Cubic
end PeriodicFronts
