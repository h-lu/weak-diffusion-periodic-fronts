module
public import Solutions.ShiftDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A one-sided bound on the centered profile over the increasing part of the speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem share_support :
    478/1000 * v / (v + 522/1000 * Sweep.reach f) ≤ share f w v := by
  have hd := reach_pos hf
  have hm := mean_pos hf hw hv
  have h₀ : 1/(v+522/1000 * Sweep.reach f) ≤ mean f w 1 v := by
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hm]
    linarith only [jensen hf hw hv hm rfl,avg_disp hf hw,hd]
  apply le_of_mul_le_mul_left _ (drop_pos hf hv)
  rw [share_mean hf hw hv,recip,one_mul,← show Sweep.reach f = disp f sHigh from rfl,
    drop_value hf hv]
  refine le_trans ?_ (sub_le_sub h₀ le_rfl)
  have hi : 0 < v+522/1000 * Sweep.reach f := by positivity
  field_simp
  ring_nf
  exact le_rfl

theorem profile_late (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    Sweep.profile f v (Cubic.level t) ≤ 2 * share f w v := by
  have hd := reach_pos hf
  have ht₀ := ht.1
  refine (profile_growth hf hv ht).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (share_support hf hw hv) (by norm_num)))
  have hi : 0 < v+522/1000 * Sweep.reach f := by positivity
  have hj : 0 < v+t * Sweep.reach f := by positivity
  rw [← mul_div_assoc,div_le_div_iff₀ hj hi]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg v),
    mul_le_mul_of_nonneg_right hl (mul_pos hv hd).le,sq_nonneg v,mul_pos hv hd]

theorem centered_late (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    |centeredProfile f w v (Cubic.level t)| ≤ share f w v := by
  rw [centeredProfile,abs_le]
  exact ⟨by linarith only [(profile_unit hf hv (Cubic.level_mem ht)).1],
    by linarith only [profile_late hf hw hv ht hl]⟩

omit hw in
theorem centered_bound (w : ℝ → ℝ) (hs : s ∈ band) :
    |centeredProfile f w v s| ≤ max (1-share f w v) (share f w v) := by
  rw [centeredProfile,abs_le]
  have hu := profile_unit hf hv hs
  exact ⟨(neg_le_neg (le_max_right _ _)).trans (by linarith only [hu.1]),
    le_trans (sub_le_sub hu.2 le_rfl) (le_max_left _ _)⟩

end ShiftMode

end PeriodicFronts
