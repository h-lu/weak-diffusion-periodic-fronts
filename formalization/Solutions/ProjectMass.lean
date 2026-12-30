module
public import Solutions.ProjectSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reducing the projection error to the absolute exterior deviation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def pressDist (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  |press f w x - press f w (f.z sLow)|

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem dist_int : IntegrableOn (pressDist f w) (Ico (f.z sLow) 1) := by
  obtain ⟨a,b,ha,_,h⟩ := bracket hf hw
  refine bounded_int (C := b) ((((press_cont hf hw).mono
    (fun _ hx => outer_mem hf hx)).sub continuousOn_const).abs) fun x hx => ?_
  obtain ⟨hu,hv⟩ := h _ (outer_mem hf hx)
  obtain ⟨hu',hv'⟩ := h _ (hf.level low_band)
  rw [pressDist,abs_abs,abs_le]
  constructor <;> linarith only [ha,hu,hv,hu',hv']

theorem signed_mass {F : ℝ → ℝ} (hi : IntegrableOn F levels)
    (he : ∀ x ∈ Ico 0 (f.z sLow), F x ≤ 0)
    (ho : ∀ x ∈ Ico (f.z sLow) 1, (1+f.z sLow)*F x ≤ C*pressDist f w x) :
    (1+f.z sLow)*(∫ x in levels, F x) ≤ C * ∫ x in Ico (f.z sLow) 1, pressDist f w x := by
  have hz := hf.level low_band
  have ht := setIntegral_nonpos (μ := volume) measurableSet_Ico he
  have hh := setIntegral_mono_on ((hi.mono_set (Ico_subset_Ico_left hz.1)).const_mul (1+f.z sLow))
    ((dist_int hf hw).const_mul C) measurableSet_Ico ho
  rw [integral_const_mul,integral_const_mul] at hh
  rw [split_levels hz hi,mul_add]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (add_nonneg zero_le_one hz.1) ht)).trans hh

theorem projection_mass (hn : Near d) (hC : 0 < C)
    (h : ∀ x ∈ levels, 1/C ≤ press f w x) :
    (1+f.z sLow) * (|project d f w - center d f w| * balanceValue d (balanceWidth d f w)) ≤
      C * ∫ x in Ico (f.z sLow) 1, pressDist f w x := by
  have hz := hf.level low_band
  have hu := add_nonneg zero_le_one hz.1
  rcases lt_trichotomy (center d f w) (project d f w) with hp|hp|hp
  · have hl := sub_nonneg.mpr hz.2.le
    refine (mul_le_mul_of_nonneg_left (upper_support hn hf hw hp.le) hu).trans
      (signed_mass hf hw (tilt_int hn hf hw hl).1 ?_ ?_)
    · exact fun _ hx => upper_good hf hw (short hz hx) hl hp.le hn
        (project_above hf hw hp (Ico_subset_Icc_self hx))
    · exact fun _ hx => upper_outer hf hw hn hx hl hp hC (h _ (outer_mem hf hx))
  · rw [hp,sub_self,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  · have hl := sub_nonneg.mpr (center_cross hn hf hw).2.le
    refine (mul_le_mul_of_nonneg_left (lower_support hn hf hw hp.le) hu).trans
      (signed_mass (F := fun x => -tilt d f w _ x) hf hw (tilt_int hn hf hw hl).1.neg ?_ ?_)
    · exact fun _ hx => lower_good hf hw (short hz hx) hl hp.le
        (project_below hf hw hp (Ico_subset_Icc_self hx))
    · exact fun _ hx => lower_outer hf hw hx hl hp hC (project_floor hf hw h)

end CutCost

end PeriodicFronts
