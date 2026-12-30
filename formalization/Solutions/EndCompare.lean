module
public import Solutions.EndSandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound for the difference of lengths at all positive pressures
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem terminal (hg : gap d ≤ 1/2) (hp : 0 < p) :
    mass f w (test d p) (CutCost.widthEnd d f w p) = EndGap.price d f w p := by
  have hz := right_mem_Icc.mpr (hf.level low_band).2.le
  rw [CutCost.widthEnd]
  apply le_antisymm
  · simpa only [sub_self,mass_zero,add_zero] using upper_price hn hf hw hg hp hz
  simpa only [sub_self,actualMass,Ioo_self,setIntegral_empty,mul_zero,sub_zero] using
    lower_price hn hf hw hp hz

theorem reduced_gap (hg : gap d ≤ 1/2) (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    let q := test d p
    let u := (TrialFlow.trial d f w).W y p
    let l := CutCost.widthEnd d f w p
    u-l ≤ multiplier 64 * q * mass f w q (1-y) ∧
    l-u ≤ multiplier 64 * q * actualMass f (1-y) := by
  have ht := test_pos hn hp
  have hm := mul_pos (multiplier_pos 64) ht
  have hu := W_bounds hn hf hw hp hy
  have hl := CutCost.end_mem hn hf hw hp
  have hb := CutCost.end_cap hn hf hw hp
  have he := terminal hn hf hw hg hp
  have h₁ := upper_price hn hf hw hg hp hy
  have h₂ := lower_price hn hf hw hp hy
  have hy' := ext_level hf hy
  have hv := (trial_bound hf hw ht le_rfl hy').1
  obtain ⟨a,_,ha,_,hh⟩ := bracket hf hw
  have hw' := (tail_bound hf hw ha (fun _ hx => (hh _ hx).1) hy').1
  dsimp only
  rcases le_total ((TrialFlow.trial d f w).W y p) (CutCost.widthEnd d f w p) with h|h
  · refine ⟨(sub_nonpos.mpr h).trans (mul_nonneg hm.le hv),?_⟩
    refine (step hn hf hw ht hu.1.le hb h (test_small hn p)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_comm.mp h₂) hm.le
  refine ⟨?_,(sub_nonpos.mpr h).trans (mul_nonneg hm.le hw')⟩
  refine (step hn hf hw ht hl.1.le hu.2.2 h (test_small hn p)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₁) hm.le

theorem width_diff (hg : gap d ≤ 1/2) (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1)
    (h : ∀ x ∈ levels, 1/5 ≤ press f w x) :
    |(TrialFlow.trial d f w).W y p - CutCost.widthEnd d f w p| * capLength d ≤
      80*multiplier 64*(1-y) := by
  obtain ⟨hu,hl⟩ := reduced_gap hn hf hw hg hp hy
  have ht := test_pos hn hp
  have hc := (cap_spec hn).1
  have hm := multiplier_pos 64
  have hv := sub_nonneg.mpr hy.2
  have he := scaled_mass_upper hf hw ht (show 1-y ∈ Icc (0:ℝ) 1 from
    ⟨hv,sub_le_self _ (ext_level hf hy).1⟩)
  have ha := (end_area hf hw h (ext_level hf hy)).2
  rw [← abs_of_pos hc.1,← abs_mul,abs_le,sub_mul]
  constructor
  · have hs := mul_le_mul_of_nonneg_left ha (mul_pos hm ht).le
    linarith only [mul_le_mul_of_nonneg_right (hl.trans hs) hc.1.le,
      mul_le_mul_of_nonneg_right (test_small hn p) (mul_nonneg hm.le hv)]
  rw [mul_assoc] at hu
  linarith only [mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_left he hm.le)) hc.1.le,
    mul_le_mul_of_nonneg_left hc.2.le (mul_nonneg hm.le hv),mul_nonneg hm.le hv]

end EndGap

end PeriodicFronts
