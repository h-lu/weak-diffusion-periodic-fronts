module
public import Solutions.TrialSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed comparison of the two constrained mass integrals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def comparison (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  velocity f w x (center d f w)

def residual (d : ℝ) (f : Shape) (w : ℝ → ℝ) (l x : ℝ) :=
  min l (1-x) * (comparison d f w x - low f x)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf

theorem actual_balance : Balances d (f.z sLow) (low f) := by
  have hz := hf.level low_band
  exact ⟨hz,fun _ hx => (div_pos (hf.vel_pos low_band hx) width_pos).le,
    low_short hf hz,low_int hf,actual_inside hf,
    (actual_level _ hz).symm.trans (actual_outside hf)⟩

include hn hw

theorem comparison_balance : Balances d (cross f w (gap d) (center d f w))
    (comparison d f w) := by
  have hp := center_pos hn hf hw
  have hz := Ioo_subset_Ico_self (center_cross hn hf hw)
  exact ⟨hz,fun _ hx => (velocity_pos hf hw (levels_open hx) hp).le,
    vel_int hf hw hp hz,weight_int hf hw hp,center_mass hn hf hw,
    (mass_level _ _ _ (levels_open hz)).symm.trans (cross_mass hf hw hn.1 hp)⟩

omit hn hf hw in
theorem residual_eq (d : ℝ) (f : Shape) (w : ℝ → ℝ) (l : ℝ) :
    residual d f w l = clipped (comparison d f w) l - clipped (low f) l := by
  ext x
  rw [residual,mul_sub]
  rfl

theorem residual_int (hl : 0 ≤ l) : IntegrableOn (residual d f w l) levels := by
  rw [residual_eq]
  exact ((comparison_balance hn hf hw).integrable hl).sub ((actual_balance hf).integrable hl)

theorem residual_total (hl : 0 ≤ l) :
    (∫ x in levels, residual d f w l x) =
      (∫ x in levels, clipped (comparison d f w) l x) - ∫ x in levels, clipped (low f) l x := by
  simp only [residual_eq,Pi.sub_apply]
  exact integral_sub ((comparison_balance hn hf hw).integrable hl) ((actual_balance hf).integrable hl)

theorem residual_sign (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ levels, press f w x ∈ Icc a b) (p : ℝ) :
    ∃ l ∈ Icc (floorWidth d a) 1,
      (p-center d f w)*(∫ x in levels, residual d f w l x) ≤ 0 := by
  have h₁ := actual_balance hf
  have h₂ := comparison_balance hn hf hw
  have hz := h₁.level
  have hc := (center_in hn hf hw ha hb h).1.1
  have he {y : ℝ} := width_lower (y := y) hn hf hw ha (fun _ hx => (h _ hx).1) hc
  rcases le_total (center d f w) p with hp|hp
  · have hl := he (left_mem_Icc.mpr hz.2.le)
    rw [W_eq,raw_left hf hw (center_pos hn hf hw)] at hl
    refine ⟨_,⟨hl.trans (min_le_right _ _),sub_le_self _ hz.1⟩,?_⟩
    have hr := sub_nonneg.mpr hz.2.le
    rw [residual_total hn hf hw hr,h₁.contact]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr (h₂.support hr))
  have hl := he (right_mem_Icc.mpr hz.2.le)
  rw [W_eq,raw_one] at hl
  refine ⟨_,⟨hl.trans (min_le_right _ _),sub_le_self _ h₂.level.1⟩,?_⟩
  have hr := sub_nonneg.mpr h₂.level.2.le
  rw [residual_total hn hf hw hr,h₂.contact]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (sub_nonneg.mpr (h₁.support hr))

end TrialFlow

end PeriodicFronts
