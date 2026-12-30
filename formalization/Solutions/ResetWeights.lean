module
public import Solutions.PressureDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint coefficients and signed interior density for the observation law
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

/-- The endpoint masses are W(0) U and W(1) V. Keeping W separate allows
the estimates for each adverse part to retain its own endpoint weight. -/
def A (f : Shape) (w : ℝ → ℝ) (y t : ℝ) :=
  (f.P (level t) y - f.mean w y) / normal f w y

def U (f : Shape) (w : ℝ → ℝ) (y : ℝ) := A f w y 0
def V (f : Shape) (w : ℝ → ℝ) (y : ℝ) := -A f w y 1
def coeff (f : Shape) (w : ℝ → ℝ) (y t : ℝ) := A f w y t * deriv (W w) t

def act (f : Shape) (w : ℝ → ℝ) (y : ℝ) (F : ℝ → ℝ) :=
  W w 0 * U f w y * F 0 + W w 1 * V f w y * F 1 +
    ∫ t in Icc (0:ℝ) 1, coeff f w y t * F t

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem A_spatial (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun y => A f w y t) levels :=
  ((pressure_cont hf (level_mem ht)).sub (mean_spatial hf hw)).div
    (normal_cont hf hw) (fun _ hy => (normal_pos hf hw hy).ne')

omit hw in
theorem A_cont (w : ℝ → ℝ) (hy : y ∈ levels) :
    ContinuousOn (A f w y) (Icc 0 1) :=
  ((compose_level (hf.P_cont hy)).sub continuousOn_const).div_const _

theorem U_cont : ContinuousOn (U f w) levels := A_spatial hf hw ⟨le_rfl,zero_le_one⟩

theorem V_cont : ContinuousOn (V f w) levels := (A_spatial hf hw ⟨zero_le_one,le_rfl⟩).neg

theorem U_pos (hy : y ∈ levels) : 0 < U f w y := by
  rw [U,A,level_zero]
  exact div_pos (sub_pos.mpr (hf.mean_inside hw hy).2) (normal_pos hf hw hy)

theorem V_pos (hy : y ∈ levels) : 0 < V f w y := by
  rw [V,A,level_one,← neg_div,neg_sub]
  exact div_pos (sub_pos.mpr (hf.mean_inside hw hy).1) (normal_pos hf hw hy)

theorem UV_bounds (hy : y ∈ levels) :
    U f w y + V f w y ∈ Icc 1 (1/(525/1000)) := by
  have hp := normal_pos hf hw hy
  obtain ⟨hl,hu⟩ := normal_bounds hf hw hy
  rw [U,V,A,A,level_zero,level_one,← sub_eq_add_neg,← sub_div,sub_sub_sub_cancel_right,
    mem_Icc,le_div_iff₀ hp,div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 525/1000)]
  constructor <;> linarith only [hl,hu]

theorem U_upper (hy : y ∈ levels) : U f w y ≤ 1/(525/1000) :=
  (le_add_of_nonneg_right (V_pos hf hw hy).le).trans (UV_bounds hf hw hy).2

theorem V_upper (hy : y ∈ levels) : V f w y ≤ 1/(525/1000) :=
  (le_add_of_nonneg_left (U_pos hf hw hy).le).trans (UV_bounds hf hw hy).2

theorem A_bounds (hy : y ∈ levels) (ht : t ∈ Icc (0:ℝ) 1) :
    A f w y t ∈ Icc (-V f w y) (U f w y) := by
  have hp := (normal_pos hf hw hy).le
  have hs := level_mem ht
  have hm := (hf.press_strict hy).antitoneOn
  unfold U V A
  rw [level_zero,level_one,neg_neg]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub (hm hs high_band hs.2) le_rfl) hp,
    div_le_div_of_nonneg_right (sub_le_sub (hm low_band hs hs.1) le_rfl) hp⟩

theorem A_abs (hy : y ∈ levels) (ht : t ∈ Icc (0:ℝ) 1) : |A f w y t| ≤ 2 := by
  obtain ⟨hl,hu⟩ := A_bounds hf hw hy ht
  rw [abs_le]
  constructor <;> linarith only [hl,hu,U_upper hf hw hy,V_upper hf hw hy]

theorem coeff_bound (hy : y ∈ levels) (ht : t ∈ Icc (0:ℝ) 1) :
    -(nMinus w t * U f w y) - nPlus w t * V f w y ≤ coeff f w y t := by
  obtain ⟨hm,hp⟩ := A_bounds hf hw hy ht
  rw [coeff,split_deriv]
  linarith only [mul_le_mul_of_nonneg_left hm (nPlus_nonneg w t),
    mul_le_mul_of_nonneg_left hp (nMinus_nonneg w t)]

theorem coeff_integrable (hy : y ∈ levels) :
    IntegrableOn (coeff f w y) (Icc (0:ℝ) 1) := by
  obtain ⟨c,hc⟩ := exists_cut hw
  exact hc.deriv_int.continuousOn_mul (A_cont hf w hy) isCompact_Icc

end Reset

end PeriodicFronts
