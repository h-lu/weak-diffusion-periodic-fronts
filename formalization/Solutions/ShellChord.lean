module
public import Solutions.ShellCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single chord test uniform in the displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def endValue (l r : ℝ) := (1-r) * (1+19/80*l)

theorem chord (hl : 0 ≤ l) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    1+(endValue l r - 1)*t ≤ (1-r*t)*poly (l*t) := by
  have hu := sub_nonneg.mpr (scaled hr ht).2
  have hv := mul_nonneg (mul_nonneg hl hr.1) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have hh : 1+19/80*(l*t) ≤ poly (l*t) := by
    unfold poly
    linarith only [sq_nonneg (l*t),pow_nonneg (mul_nonneg hl ht.1) 3]
  unfold endValue
  linarith only [hv,mul_le_mul_of_nonneg_left hh hu]

theorem chord_test (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hk : 0 < k) (hl : 0 ≤ l) (h : l ≤ k*(2-capLength d)*Sweep.reach f)
    (hr : r ∈ Ico (0:ℝ) 1) (hr' : capLength d ≤ 4*r-2*r^2)
    (he : (2-capLength d)^2 ≤ k*Observation.ratio*endValue l r) :
    mass f w (price d k) (capLength d) ≤ gap d := by
  have hp := price_pos hn hk
  rw [← price_mul hn k] at h
  have hm : 0 < endValue l r :=
    mul_pos (sub_pos.mpr hr.2) (add_pos_of_pos_of_nonneg one_pos (by positivity))
  have hu : 0 < 1+(endValue l r-1)*0 := by simp
  have hv : 0 < 1+(endValue l r-1)*1 := by linarith only [hm]
  have hh := segment hf hw hp (EndGap.cap_mem hn) le_rfl le_rfl zero_le_one hu hv
    (fun t ht => rescale hf hw hp (EndGap.cap_mem hn) hl h (Ico_subset_Icc_self hr)
      hr' ht (secant_pos hu hv ht).le (chord hl (Ico_subset_Icc_self hr) ht))
  rw [mul_zero,mass_zero,mul_one,sub_zero,mul_zero,add_zero,mul_one,
    show 1+(endValue l r-1) = endValue l r by ring,one_mul,sub_zero] at hh
  apply enough hn hk hh
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hm]
  exact he

end ShellBound

end PeriodicFronts
