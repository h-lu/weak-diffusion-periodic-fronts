module
public import Solutions.PowerHardyObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound for the average exterior density from two independent mass constraints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow JointMass FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def limit (d : ℝ) := 253/100 + 9/10*gap d

theorem volume_limit (hn : Near d) : Ceiling.scaled d ≤ 253/100+2/3*gap d := by
  rw [Observation.ceiling hn]
  linarith only [Observation.ratio_bounds.2]

theorem small_algebra (hn : Near d) (hx : x ∈ levels)
    (h : (5/2+gap d/2)*(1-x) ≤ gap d) :
    Ceiling.scaled d * volumeFactor x - (478/1000)*(1-x)^2 ≤ limit d*(1-x) := by
  have hy := sub_pos.mpr hx.2
  have hc := Ceiling.scaled_pos hn.low
  have h₁ : 1-x ≤ 1/2 := by
    by_contra! he
    linarith only [h,hn.2,mul_lt_mul_of_pos_left he (show 0 < 5/2+gap d/2 from
      add_pos (by norm_num) (half_pos hn.1))]
  have h₂ : 1/(1+x) ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith only [hx.1] : 0 < 1+x)]
    linarith only [h₁]
  have h₃ : Ceiling.scaled d/3-478/1000 ≤ (7/30)*(5/2+gap d/2) := by
    linarith only [volume_limit hn,hn.2]
  have h₄ := (volume_bound hx).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h₂ (div_nonneg (sq_nonneg _) two_pos.le)))
  rw [limit]
  linarith only [mul_le_mul_of_nonneg_left h₄ hc.le,
    mul_le_mul_of_nonneg_right (volume_limit hn) hy.le,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (1-x)),mul_le_mul_of_nonneg_right h hy.le]

theorem large_algebra (hn : Near d) (hx : x ∈ levels)
    (h : gap d ≤ (5/2+gap d/2)*(1-x)) :
    gap d+(1-x)^2 ≤ limit d*(1-x) := by
  have hh : 0 ≤ 1-(2/5)*(1-x) := by linarith only [hx.1]
  rw [limit]
  linarith only [mul_le_mul_of_nonneg_right h hh,
    mul_nonneg hn.1.le (sq_nonneg (1-x)),hx.2]

theorem average_limit (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hx : x ∈ Ico ((G t).z sLow) 1) : JointMass.average (G t) x ≤ limit d/2 := by
  have hf := ho.1 t
  have hi := outer_mem hf hx
  have ht := tail_value hf hi
  rw [JointMass.average,div_le_iff₀ (sub_pos.mpr hx.2)]
  rcases le_total ((5/2+gap d/2)*(1-x)) (gap d) with h|h
  · have hd : 478/1000 ≤ Sweep.reach (G t)-tariff (G t) := by
      rw [tariff]
      linarith only [Sweep.reach_ge hf]
    linarith only [ht,small_algebra hn hi h,actual_le hn hw ho t hi,
      mul_le_mul_of_nonneg_right hd (sq_nonneg (1-x))]
  have hd : tariff (G t) ≤ 1 := by linarith only [Observation.tariff_gap hn hf,hn.1]
  linarith only [ht,large_algebra hn hi h,actual_order hf hx,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (1-x))]

end ShortCrossing

end PeriodicFronts
