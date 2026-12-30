module
public import Solutions.TwinPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An integrable spatial majorant for every matched potential derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

def remainder (H : Coupling d) (t x : ℝ) :=
  2*(-H.coef t x*(B x*H.nr t)+H.nl t*H.press t x)
def remC (k K : ℝ) := 2*(elliptic k*demandC k K + demandC k K*k⁻¹)
def pushC (k K : ℝ) := remC k K + 2*elliptic k

theorem decompose (H : Coupling d) (t x : ℝ) :
    H.push t x = H.remainder t x - 2*H.coef t x*(B x*H.mode t x) := by
  unfold push remainder
  ring

theorem rec_bound {U : Positions} (hv : View d k K (centered U t) s (shift U t) z)
    (hx : x ∈ openLevels) : |recSlope (Plan.slope U t) x| ≤ k⁻¹ := by
  have hp := hv.data.pos
  have hl := (slope_mem hv hx).1
  rw [recSlope,abs_of_pos (inv_pos.mpr (hp.trans_le hl))]
  exact inv_anti₀ hp hl

theorem demandC_pos (hk : 0 < k) (hK : 0 < K) : 0 < demandC k K :=
  add_pos (mul_pos (by norm_num) (viewC_pos hk hK))
    (mul_pos (by norm_num) (timeC_pos (half_pos hk) (levelC_pos hk hK)))

theorem remC_pos (hk : 0 < k) (hK : 0 < K) : 0 < remC k K := by
  have h := demandC_pos hk hK
  have he := elliptic_pos hk
  unfold remC
  positivity

theorem pushC_pos (hk : 0 < k) (hK : 0 < K) : 0 < pushC k K :=
  add_pos (remC_pos hk hK) (mul_pos (by norm_num) (elliptic_pos hk))

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem demand_norm (ha : 0 < H.amp) (t : ℝ) : |H.nr t|+|H.nl t| ≤ demandC k K := by
  rw [nr,nl,abs_div,abs_div,← add_div,abs_of_pos ha,div_le_iff₀ ha]
  exact h₀.bounded t

theorem nr_bound (ha : 0 < H.amp) (t : ℝ) : |H.nr t| ≤ demandC k K :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (h₀.demand_norm ha t)

theorem nl_bound (ha : 0 < H.amp) (t : ℝ) : |H.nl t| ≤ demandC k K :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h₀.demand_norm ha t)

theorem coef_bound (t : ℝ) (hx : x ∈ openLevels) : |H.coef t x| ≤ elliptic k := by
  rw [coef,product,abs_mul]
  exact mul_le_mul (rec_bound (h₀.read₁ t) hx) (rec_bound (h₀.read₂ (H.f t)) hx)
    (abs_nonneg _) (inv_pos.mpr h₀.pos).le

theorem press_bound (t : ℝ) (hx : x ∈ openLevels) : |H.press t x| ≤ k⁻¹ :=
  rec_bound (h₀.read₂ (H.f t)) hx

theorem rem_bound (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ openLevels) :
    |H.remainder t x| ≤ remC k K := by
  rw [remainder,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
  · rw [abs_mul,abs_neg]
    exact mul_le_mul (h₀.coef_bound t hx) (Mix.abs_unit_mul (Mix.abs_B hx)
      (h₀.nr_bound ha t)) (abs_nonneg _) (elliptic_pos h₀.pos).le
  rw [abs_mul]
  exact mul_le_mul (h₀.nl_bound ha t) (h₀.press_bound t hx) (abs_nonneg _)
    (demandC_pos h₀.pos h₀.big).le

theorem density_norm (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels) :
    |B x*H.mode t x| ≤ Green.size x := by
  have hh := (Mix.density_bound (h₀.slice t).1.finite hx).trans (h₀.size_le t)
  rw [mode,← mul_div_assoc,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have he : Green.size x = ((1-x)^light)⁻¹ := by
    rw [Green.size,Green.power,show (-1:ℝ)/4 = -light by norm_num [light],
      Real.rpow_neg (sub_nonneg.mpr hx.2.le)]
  rw [he,le_inv_mul_iff₀ (Mix.weight_pos light hx)]
  exact hh

theorem push_bound (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels) :
    |H.push t x| ≤ pushC k K*Green.size x := by
  have hp := (Green.size_pos hx).le
  have hh := mul_le_mul (h₀.coef_bound t (levels_open hx)) (h₀.density_norm ha t hx)
    (abs_nonneg _) (elliptic_pos h₀.pos).le
  rw [H.decompose]
  apply (abs_sub _ _).trans
  rw [mul_assoc,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,pushC]
  linarith only [hh,(h₀.rem_bound ha t (levels_open hx)).trans
    (le_mul_of_one_le_right (remC_pos h₀.pos h₀.big).le (Green.size_one hx)),
    mul_nonneg (elliptic_pos h₀.pos).le hp]

end Good

end Coupling

end Twin

end PeriodicFronts
