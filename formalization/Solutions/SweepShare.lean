module
public import Solutions.SweepTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Upper support and the exact mean of the normalized drop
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

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw

theorem mean_disp_lower : 19/40 * reach f ≤ avg f w (disp f) := by
  have hu := early_upper (C := reach f^2/8) hw (bow_cont hf) (by positivity) (fun t _ => by
    rw [bow]
    linarith only [sq_nonneg (2*disp f (Cubic.level t) - reach f)])
  apply le_of_mul_le_mul_right _ (time_pos hf hw)
  linarith only [hu,late_pos (fun _ hs => bow_pos hf hs) w,avg_disp_exact hf hw,
    mul_le_mul_of_nonneg_right (time_lower hf hw) (reach_pos hf).le]

include hv

theorem share_bounds : share f w v ∈ Icc 0 (525/1000) := by
  have hc := profile_cont hf hv
  have hd := reach_pos hf
  constructor
  · rw [← avg_const hf hw 0]
    exact avg_le hf hw continuousOn_const hc (fun _ hs => (profile_unit hf hv hs).1)
  have hu := avg_le (H := fun s => (-(reach f)⁻¹)*disp f s + 1)
    hf hw hc ((continuousOn_const.mul (disp_cont hf)).add continuousOn_const) fun s hs =>
      (profile_bounds hf hv hs).2.trans_eq (by rw [frac]; ring)
  rw [avg_affine hf hw (disp_cont hf)] at hu
  apply hu.trans
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,mul_right_comm (-_),neg_mul,inv_mul_cancel₀ hd.ne']
  linarith only [mean_disp_lower hf hw]

omit hw in
theorem recover_profile (s : ℝ) :
    drop f v * profile f v s = recip f 1 v s - recip f 1 v sHigh := by
  rw [profile,mul_div_cancel₀ _ (drop_pos hf hv).ne']

theorem share_mean :
    drop f v * share f w v = mean f w 1 v - recip f 1 v sHigh := by
  have he := avg_affine hf hw (profile_cont hf hv) (drop f v) (recip f 1 v sHigh)
  simp only [recover_profile hf hv,sub_add_cancel] at he
  exact (eq_sub_iff_add_eq.mpr he.symm)

theorem centered (s : ℝ) :
    recip f 1 v s - mean f w 1 v = drop f v * (profile f v s - share f w v) := by
  rw [mul_sub,recover_profile hf hv,share_mean hf hw hv]
  ring

theorem share_formula :
    share f w v = (v/reach f)*(1+v/reach f)*gain f w v - v/reach f := by
  have he := share_mean hf hw hv
  rw [drop_value hf hv,recip,one_mul] at he
  have hd := reach_pos hf
  have ht := add_pos hv hd
  change reach f/(v*(v+reach f))*share f w v = mean f w 1 v - 1/(v+reach f) at he
  unfold gain
  field_simp at he ⊢
  linarith only [he]

end Sweep

end PeriodicFronts
