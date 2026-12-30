module
public import Solutions.TrialOptBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized primitive of the prescribed entropy integrand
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

theorem cut_eq (U : ℝ → ℝ) (hl : 0 < l) (x : ℝ) : cut U l x = clipped U l x / l := by
  rw [cut,clipped,← div_mul_eq_mul_div]
  rcases le_total x (1-l) with he|he
  · rw [cut_left hl he,min_eq_left (by linarith only [he]),div_self hl.ne']
  rw [cut_right hl he,min_eq_right (by linarith only [he])]

theorem Balances.cut_contact {U : ℝ → ℝ} (h : Balances d z U) :
    (∫ x in levels, cut U (1-z) x) - scaledMass d - gap d / (2*(1-z)) = 0 := by
  have hz := sub_pos.mpr h.level.2
  simp_rw [cut_eq U hz]
  rw [integral_div,h.contact]
  field_simp
  ring

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem opt_zero (hp : 0 < p) : optValue d f w p 0 = 0 := by
  rw [optValue,opt_inner hn hf hw hp (hf.level low_band).1,cutValue,trialPart,
    Ico_self,Measure.restrict_empty,integral_zero_measure,zero_add]
  exact (actual_balance hf).cut_contact

theorem integrand_int_y (hp : 0 < p) :
    IntegrableOn (fun x => integrand d f w x p) levels := by
  obtain ⟨a,b,ha,_,h⟩ := bracket hf hw
  exact bounded_int
    (integrand_cont hn hf hw continuousOn_id continuousOn_const (fun _ hx => hx) (fun _ _ => hp))
    (fun _ hx => integrand_bound hn hf hw (lt_min ha hp)
      (fun _ hy => (min_le_left _ _).trans (h _ hy).1) (min_le_right _ _) hx)

theorem opt_integral (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1) :
    optValue d f w p y = ∫ x in Ico 0 y, integrand d f w x p := by
  have hi := interval_levels (integrand_int_y hn hf hw hp) (left_mem_Icc.mpr zero_le_one) hy
  have hc := (opt_space_cont hn hf hw hp).mono (Icc_subset_Icc_right hy.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hc
    (fun _ hx => opt_space hn hf hw hp ⟨hx.1,hx.2.trans_le hy.2⟩) hi
  rw [intervalIntegral.integral_of_le hy.1,← integral_Ico_eq_integral_Ioc,
    opt_zero hn hf hw hp,sub_zero] at he
  exact he.symm

theorem opt_tail (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1) :
    optValue d f w p 1 - optValue d f w p y = ∫ x in Ico y 1, integrand d f w x p := by
  rw [opt_integral hn hf hw hp (right_mem_Icc.mpr zero_le_one),opt_integral hn hf hw hp hy,
    ico_split hy.1 hy.2 (integrand_int_y hn hf hw hp),add_sub_cancel_left]

end TrialFlow

end PeriodicFronts
