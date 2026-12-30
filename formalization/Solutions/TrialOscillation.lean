module
public import Solutions.TrialEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of the comparison level and a uniform entropy estimate by pressure oscillation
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

def penalty (d a : ℝ) := a * floorWidth d a ^ 2

theorem penalty_pos (hn : Near d) (ha : 0 < a) : 0 < penalty d a :=
  mul_pos ha (sq_pos_of_pos (floor_pos hn ha))

theorem cancel_scalar (ha : 0 < a) (h : m*u ≤ (x-c)*v) (hv : |v| ≤ 1/a) (p : ℝ) :
    a*m*u ≤ |x-p| + a*(p-c)*v := by
  have hr := mul_le_mul_of_nonneg_left hv (abs_nonneg (x-p))
  rw [mul_one_div] at hr
  have hl := (le_abs_self ((x-p)*v)).trans ((abs_mul _ _).trans_le hr)
  linarith only [mul_le_mul_of_nonneg_left h ha.le,(le_div_iff₀ ha).mp hl]

def fluctuation (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  press f w x - press f w 0

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem fluct_cont : ContinuousOn (fluctuation f w) levels :=
  (press_cont hf hw).sub continuousOn_const

theorem fluct_bound :
    ∃ b, 0 < b ∧ ∀ x ∈ levels, |fluctuation f w x| ≤ b := by
  obtain ⟨_,b,_,hb,h⟩ := bracket hf hw
  exact ⟨b,hb,fun _ hx => bounded_diff ⟨(press_pos hf hw hx).le,(h _ hx).2⟩
    ⟨(press_pos hf hw zero_level).le,(h _ zero_level).2⟩⟩

theorem fluct_abs_int : IntegrableOn (fun x => |fluctuation f w x|) levels := by
  obtain ⟨b,_,h⟩ := fluct_bound hf hw
  exact bounded_int (C := b) (fluct_cont hf hw).abs (fun x hx => (abs_abs _).trans_le (h x hx))

theorem fluct_sq_int : IntegrableOn (fun x => fluctuation f w x ^ 2) levels := by
  obtain ⟨b,_,h⟩ := fluct_bound hf hw
  apply bounded_int (C := b^2) ((fluct_cont hf hw).pow 2)
  intro x hx
  rw [Pi.pow_apply,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2

include hn

theorem entropy_oscillation (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ levels, press f w x ∈ Icc a b) :
    penalty d a * (trial d f w).H ≤ ∫ x in levels, |fluctuation f w x| := by
  obtain ⟨l,hl,he⟩ := residual_sign hn hf hw ha hb h (press f w 0)
  have hc := (center_in hn hf hw ha hb h).1.1
  have hh := fun x hx => (h x hx).1
  have h₀ := (floor_pos hn ha).le.trans hl.1
  have hi := fluct_abs_int hf hw
  have hj := (residual_int hn hf hw h₀).const_mul (a*(press f w 0-center d f w))
  have hm := setIntegral_mono_on ((energy_int hn hf hw).const_mul (penalty d a)) (hi.add hj)
    measurableSet_Ico fun x hx => cancel_scalar ha (scaled_energy hn hf hw ha hh hc hl hx)
      (residual_bound hn hf hw ha h₀ hx hh hc) (press f w 0)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,mul_assoc a] at hm
  exact hm.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le he))

theorem entropy_square (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ levels, press f w x ∈ Icc a b) :
    (penalty d a * (trial d f w).H)^2 ≤ ∫ x in levels, fluctuation f w x ^ 2 := by
  let u := penalty d a * (trial d f w).H
  have hu : 0 ≤ u := mul_nonneg (penalty_pos hn ha).le (H_nonneg hn hf hw)
  have hi := (fluct_abs_int hf hw).const_mul (2*u)
  have hj := fluct_sq_int hf hw
  have hk := integrableOn_const (C := u^2) (μ := volume) (s := levels) measure_Ico_lt_top.ne
  have he := setIntegral_mono_on hi (hj.add hk) measurableSet_Ico fun x _ => by
    change 2*u*|fluctuation f w x| ≤ fluctuation f w x^2 + u^2
    linarith only [sq_nonneg (|fluctuation f w x|-u),sq_abs (fluctuation f w x)]
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hj hk,setIntegral_const,smul_eq_mul] at he
  have hv : volume.real levels = 1 := by simp [levels,volume_real_Ico]
  rw [hv,one_mul] at he
  change u^2 ≤ _
  have hv' : u ≤ _ := entropy_oscillation hn hf hw ha hb h
  linarith only [he,mul_le_mul_of_nonneg_left hv' hu]

end TrialFlow

end PeriodicFronts
