module
public import Solutions.EndDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A bounded transform of positive pressure and its two secants
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def tilt (p t : ℝ) := p^2/(p+t)

def cost (u : ℝ) := 4*|u| + 80*u^2

theorem cost_nonneg (u : ℝ) : 0 ≤ cost u := by unfold cost; positivity

theorem tilt_bounds (hp : 0 < p) (ht : 0 < t) : tilt p t ∈ Icc (0:ℝ) p := by
  rw [tilt]
  refine ⟨by positivity,(div_le_iff₀ (add_pos hp ht)).mpr ?_⟩
  linarith only [mul_pos hp ht]

theorem tilt_anti (hp : 0 < p) (ht : 0 < t) (h : t ≤ s) : tilt p s ≤ tilt p t :=
  div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hp ht) (add_le_add_right h _)

theorem tilt_self (hp : 0 < p) : tilt p p = p/2 := by
  unfold tilt
  field_simp
  ring

theorem tilt_lower (hp : 0 < p) (ht : 1/5 ≤ t) (hl : t ≤ p) (hu : p ≤ s) :
    p^2 * (1/t - 1/p) ≤ cost (tilt p t - tilt p s) := by
  have ht0 : 0 < t := by linarith only [ht]
  have ha := tilt_anti hp hp hu
  rw [tilt_self hp] at ha
  have hb : 3*p - t ≤ 4*tilt p t := by
    rw [tilt,← mul_div_assoc,le_div_iff₀ (add_pos hp ht0)]
    linarith only [sq_nonneg (p-t)]
  have hc : p-t ≤ 4*|tilt p t - tilt p s| := by
    linarith only [hb,ha,le_abs_self (tilt p t - tilt p s)]
  have hd := pow_le_pow_left₀ (sub_nonneg.mpr hl) hc 2
  rw [mul_pow,sq_abs] at hd
  have he : p^2 * (1/t - 1/p) = (p-t) + (p-t)^2/t := by field_simp; ring
  have hf : (p-t)^2/t ≤ 5*(p-t)^2 := by
    rw [div_le_iff₀ ht0]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (p-t))]
  rw [cost,he]
  linarith only [hc,hd,hf]

theorem tilt_upper (hp : 0 < p) (hs : 0 < s) (hl : s ≤ p) (hu : p ≤ t) :
    p^2 * (1/p - 1/t) ≤ cost (tilt p t - tilt p s) := by
  have ht := hp.trans_le hu
  have ha := tilt_anti hp hs hl
  rw [tilt_self hp] at ha
  have hb : 4*tilt p t ≤ p + p^2/t := by
    rw [tilt,← mul_div_assoc,div_le_iff₀ (add_pos hp ht)]
    have he : p^2/t*(p+t) = (p^2*(p+t))/t := by ring
    rw [add_mul,he,add_comm (p * (p+t)),← sub_le_iff_le_add,le_div_iff₀ ht]
    linarith only [mul_nonneg hp.le (sq_nonneg (p-t))]
  have he : p^2 * (1/p - 1/t) = p - p^2/t := by field_simp
  rw [cost,he]
  linarith only [ha,hb,neg_le_abs (tilt p t - tilt p s),sq_nonneg (tilt p t - tilt p s)]

end EndGap

end PeriodicFronts
