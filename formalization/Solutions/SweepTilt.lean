module
public import Solutions.SweepProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalizing the pressure drop at arbitrary positive velocity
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

def drop (f : Shape) (v : ℝ) := recip f 1 v sLow - recip f 1 v sHigh
def profile (f : Shape) (v s : ℝ) := (recip f 1 v s - recip f 1 v sHigh) / drop f v
def share (f : Shape) (w : ℝ → ℝ) (v : ℝ) := avg f w (profile f v)
def weight (f : Shape) (w : ℝ → ℝ) (v : ℝ) := form w (profile f v)

theorem drop_eq (f : Shape) (v : ℝ) :
    drop f v = 1/v - 1/(v+reach f) := by simp only [drop,recip,one_mul,disp_low,add_zero,reach]

theorem profile_high (f : Shape) (v : ℝ) : profile f v sHigh = 0 := by simp [profile]

variable (hf : f.Valid d) (hv : 0 < v)
include hf hv

theorem drop_pos : 0 < drop f v := by
  rw [drop_eq,sub_pos]
  exact one_div_lt_one_div_of_lt hv (lt_add_of_pos_right _ (reach_pos hf))

theorem drop_value : drop f v = reach f/(v*(v+reach f)) := by
  have hh := add_pos hv (reach_pos hf)
  rw [drop_eq]
  field_simp
  ring

theorem profile_low : profile f v sLow = 1 := div_self (drop_pos hf hv).ne'

theorem profile_cont : ContinuousOn (profile f v) band :=
  ((recip_cont hf zero_le_one hv).sub continuousOn_const).div_const _

theorem profile_eq (hs : s ∈ band) :
    profile f v s = v*(1-frac f s)/(v+disp f s) := by
  have ht := trial_den hf hv hs
  have hr := reach_pos hf
  have hh := add_pos hv hr
  rw [profile,drop_value hf hv,recip,recip,one_mul,one_mul,frac]
  change (1/(v+disp f s)-1/(v+reach f))/(reach f/(v*(v+reach f))) = _
  field_simp
  ring

theorem profile_bounds (hs : s ∈ band) :
    profile f v s ∈ Icc 0 (1-frac f s) := by
  have h := sub_nonneg.mpr (frac_mem hf hs).2
  rw [profile_eq hf hv hs]
  refine ⟨div_nonneg (mul_nonneg hv.le h) (trial_den hf hv hs).le,
    (div_le_iff₀ (trial_den hf hv hs)).mpr ?_⟩
  linarith only [mul_nonneg (disp_nonneg hf hs) h]

theorem profile_unit (hs : s ∈ band) :
    profile f v s ∈ Icc (0:ℝ) 1 :=
  ⟨(profile_bounds hf hv hs).1,(profile_bounds hf hv hs).2.trans
    (sub_le_self _ (frac_mem hf hs).1)⟩

theorem profile_tail (ht : t ∈ Icc (0:ℝ) 1) :
    profile f v (Cubic.level t) ≤ 1-t :=
  (profile_bounds hf hv (Cubic.level_mem ht)).2.trans (sub_le_sub_left (spread hf ht) _)

theorem profile_growth (ht : t ∈ Icc (0:ℝ) 1) :
    profile f v (Cubic.level t) ≤ v*(1-t)/(v+t*reach f) := by
  have hl := mul_le_mul_of_nonneg_right (spread hf ht) (reach_pos hf).le
  rw [recover_frac hf] at hl
  rw [profile_eq hf hv (Cubic.level_mem ht)]
  exact div_le_div₀ (mul_nonneg hv.le (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (spread hf ht) _) hv.le)
    (add_pos_of_pos_of_nonneg hv (mul_nonneg ht.1 (reach_pos hf).le)) (add_le_add le_rfl hl)

end Sweep

end PeriodicFronts
