module
public import Solutions.TrialOptIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# At the central pressure the trial balance fits under the cap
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

theorem velocity_mono (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) :
    MonotoneOn (fun x => velocity f w x p) levels := by
  intro x hx y hy hxy
  apply ((mean_anti hf hw zero_le_one).le_iff_ge
    (velocity_pos hf hw (levels_open hy) hp) (velocity_pos hf hw (levels_open hx) hp)).mp
  rw [mean_velocity hf hw (levels_open hy) hp,mean_velocity hf hw (levels_open hx) hp]
  exact mul_le_mul_of_nonneg_left (B_anti hx hy hxy) hp.le

theorem Balances.width_le {U : ℝ → ℝ} (hn : Near d) (h : Balances d z U)
    (hm : MonotoneOn U levels) : 1-z ≤ capLength d := by
  have hz := h.level
  have hi : Ico z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have h₁ := setIntegral_mono_on h.prior (integrableOn_const (C := U z) measure_Ico_lt_top.ne)
    measurableSet_Ico (fun _ hx => hm (short hz hx) hz hx.2.le)
  rw [h.inner,setIntegral_const,volume_real_Ico,smul_eq_mul,sub_zero,max_eq_left hz.1] at h₁
  obtain ⟨ht,he⟩ := Ceiling.tail_weight hz
  have h₂ := setIntegral_mono_on (ht.mul_const (U z)) (h.moment.mono_set hi)
    measurableSet_Ico (fun _ hx => mul_le_mul_of_nonneg_left (hm hz (hi hx) hx.1)
      (sub_nonneg.mpr hx.2.le))
  rw [integral_mul_const,he] at h₂
  have h₃ : (1-z)^2 * U z ≤ gap d := by linarith only [h₂,h.outer]
  apply ((Ceiling.monotone hn).le_iff_le (show 1-z ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩) (Ioo_subset_Icc_self (cap_spec hn).1)).mp
  rw [Ceiling.residual,Ceiling.residual,(cap_spec hn).2,sub_self,sub_nonpos,sub_sub_cancel]
  change scaledMass d * (1-z)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1-z)),
    mul_le_mul_of_nonneg_right h₃ hz.1]

theorem opt_center (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    optValue d f w (center d f w) 1 = 0 := by
  have h := comparison_balance hn hf hw
  have he := h.width_le hn (velocity_mono hf hw (center_pos hn hf hw))
  rw [optValue,opt_outer _ _ _ _ (hf.level low_band).2.le,W_eq,raw_one,min_eq_right he,
    cutValue,actualPart,Ico_self,Measure.restrict_empty,integral_zero_measure,add_zero]
  exact h.cut_contact

end TrialFlow

end PeriodicFronts
