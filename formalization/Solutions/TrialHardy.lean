module
public import Solutions.TrialOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A Hardy inequality for bounded pressures on the open level interval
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

open Green

theorem sq_of_abs {U : ℝ → ℝ} (hb : ∀ x ∈ levels, |U x| ≤ C) (hx : x ∈ levels) :
    |square U x| ≤ C^2 := by
  rw [square,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb _ hx) 2

theorem hardy_bounded {U : ℝ → ℝ} (hu : Green.Smooth U) (h₀ : U 0 = 0)
    (hb : ∀ x ∈ levels, |U x| ≤ b) (hc : ∀ x ∈ levels, |endSlope U x| ≤ C) :
    IntegrableOn (square (endSlope U)) levels ∧
      (∫ x in levels, U x ^ 2) ≤ 4*(∫ x in levels, square (endSlope U) x) := by
  have hm : ContinuousOn (endSlope U) levels :=
    (continuousOn_const.sub continuousOn_id).mul hu.diff.cont
  have hsi : IntegrableOn (square U) levels := bounded_int (F := square U) hu.square.cont (fun _ hx => sq_of_abs hb hx)
  have hei : IntegrableOn (square (endSlope U)) levels := bounded_int (F := square (endSlope U)) (hm.pow 2) (fun _ hx => sq_of_abs hc hx)
  have hi : IntegrableOn (hardyTerm U) levels := by
    refine bounded_int (C := 2*b^2 + C^2) (hu.square.cont.neg.add
      ((continuousOn_const.mul hu.cont).mul hm)) (fun x hx => ?_)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hc x hx) 2
    rw [sq_abs] at h₁ h₂
    exact (scalar_hardy (U x) (endSlope U x)).1.trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ two_pos.le) h₂)
  have hv := (hu.hardy_deriv zero_level).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hw : Tendsto (fun x => (1-x)*square U x) (𝓝[<] 1) (𝓝 0) := by
    refine vanish_by_square (C := b^2) fun _ hx => (sq_of_abs hb hx).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (size_one hx))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hx => hu.hardy_deriv (Ioo_subset_Ico_self hx))
    ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr hi) hv hw
  have hz : (∫ x in levels, hardyTerm U x) = 0 := by
    rw [levels,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,he]
    simp [square,h₀]
  have hk := hei.const_mul (4:ℝ)
  have hh := setIntegral_mono_on (hi.const_mul (2:ℝ)) (hk.sub hsi) measurableSet_Ico
    (fun x _ => (scalar_hardy (U x) (endSlope U x)).2)
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul,hz,integral_sub hk hsi,integral_const_mul,mul_zero] at hh
  exact ⟨hei,sub_nonneg.mp hh⟩

def centeredPress (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  mirrorPress f w x - mirrorPress f w 0

theorem centered_eq (f : Shape) (w : ℝ → ℝ) (hx : x ∈ levels) :
    centeredPress f w x = fluctuation f w x :=
  congrArg₂ (· - ·) (mirror_eqOn f w hx) (mirror_eqOn f w zero_level)

theorem centered_grad (hr : Regular f w) (hx : x ∈ levels) :
    deriv (centeredPress f w) x = deriv (mirrorPress f w) x :=
  ((Mix.diff hr.smooth (levels_open hx)).sub_const _).deriv

theorem pressure_hardy (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    IntegrableOn (square (endSlope (centeredPress f w))) levels ∧
    (∫ x in levels, fluctuation f w x ^ 2) ≤
      4*(∫ x in levels, square (endSlope (centeredPress f w)) x) := by
  obtain ⟨b,_,hb⟩ := fluct_bound hf hw
  obtain ⟨C,_,hc⟩ := hr.bounded
  have hu : Green.Smooth (centeredPress f w) := fun _ hx =>
    (hr.smooth.contDiffAt (isOpen_Ioo.mem_nhds (levels_open hx))).sub contDiffAt_const
  rw [setIntegral_congr_fun (show MeasurableSet levels from measurableSet_Ico)
    (show EqOn (fun x => fluctuation f w x ^ 2) (fun x => centeredPress f w x ^ 2) levels from
      fun _ hx => congrArg (· ^ 2) (centered_eq f w hx).symm)]
  refine hardy_bounded (b := b) (C := C) hu (sub_self _) (fun _ hx => ?_) (fun x hx => ?_)
  · rw [centered_eq _ _ hx]
    exact hb _ hx
  have he := hc x hx
  rw [abs_mul,abs_of_pos (B_pos (levels_open hx))] at he
  rw [endSlope,centered_grad hr hx,abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
  exact (mul_le_mul_of_nonneg_right (B_lower hx) (abs_nonneg _)).trans he

end TrialFlow

end PeriodicFronts
