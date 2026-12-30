module
public import Solutions.EndCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An integrable majorant from the two width bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def spread := 80 * multiplier 64

def denominator (ρ k y : ℝ) := ρ^2 + k*(1-y)

theorem spread_one : 1 ≤ spread := by
  rw [spread]
  linarith only [multiplier_one (by norm_num : (0:ℝ)≤64)]

theorem spread_pos : 0 < spread := zero_lt_one.trans_le spread_one

theorem denominator_pos (hc : 0 < ρ) (hk : 0 ≤ k) (hy : y ≤ 1) :
    0 < denominator ρ k y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (mul_nonneg hk (sub_nonneg.mpr hy))

theorem capped (hc : ρ ∈ Ioc (0:ℝ) 1) (hk : 1 ≤ k) (hy : 0 ≤ y) (hu : 0 < u)
    (hyu : y ≤ u) (huρ : u ≤ ρ) (hl : l ∈ Icc 0 ρ) (he : |u-l| * ρ ≤ k*y) :
    (ρ^2+k*y)*((|u-l| + y^2/u)/2) ≤ 2*k*ρ*y := by
  have hv : |u-l| ≤ ρ := bounded_diff ⟨hu.le,huρ⟩ hl
  have hr := hc.1.le
  have ht := zero_le_one.trans hk
  have h₁ : y^2/u ≤ y := by
    rw [div_le_iff₀ hu,sq]
    exact mul_le_mul_of_nonneg_left hyu hy
  have h₂ : (ρ^2+k*y)*|u-l| ≤ 2*k*ρ*y := by
    linarith only [mul_le_mul_of_nonneg_left he hr,
      mul_le_mul_of_nonneg_left hv (mul_nonneg ht hy)]
  have h₃ : (ρ^2+k*y)*(y^2/u) ≤ 2*k*ρ*y := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ρ^2+k*y)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (hc.2.trans hk) (mul_nonneg hr hy),
      mul_le_mul_of_nonneg_left (hyu.trans huρ) (mul_nonneg ht hy)]
  linarith only [h₂,h₃]

theorem envelope_control (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hg : gap d ≤ 1/2) (h : ∀ x ∈ levels, 1/5 ≤ press f w x)
    (hy : y ∈ Ico (f.z sLow) 1) :
    denominator (capLength d) spread y * CutCost.envelope d f w y ≤
      2*spread*capLength d*(1-y) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  have hc := (cap_spec hn).1
  have hu := CutCost.width_mem hn hf hw hy
  have hl := CutCost.end_mem hn hf hw hp
  exact capped (Ioo_subset_Ioc_self hc) spread_one (sub_nonneg.mpr hy.2.le)
    hu.1 hu.2.1 hu.2.2 ⟨hl.1.le,CutCost.end_cap hn hf hw hp⟩
    (width_diff hn hf hw hg hp (Ico_subset_Icc_self hy) h)

end EndGap

end PeriodicFronts
