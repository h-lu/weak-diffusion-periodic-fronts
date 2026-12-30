module
public import Solutions.ShiftDrive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive pressure derivative magnitude and an oriented ratio of two integrals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

theorem integral_proportion {F H : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0))
    (hH : ContinuousOn H (Ioi 0)) (h : ∀ p > 0, 0 < H p) (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ uIcc a b, 0 < p ∧
      (∫ q in a..b, F q) = F p / H p * ∫ q in a..b, H q := by
  by_cases he : b = a
  · subst b
    exact ⟨a,left_mem_uIcc,ha,by simp⟩
  let u := ∫ q in a..b, F q
  let v := ∫ q in a..b, H q
  have hd (p : ℝ) (hp : p ∈ uIcc a b) :
      HasDerivAt (fun t => u*(∫ q in a..t, H q) - v*(∫ q in a..t, F q))
        (u*H p - v*F p) p :=
    ((pressure_primitive hH ha (pos_interval ha hb hp)).const_mul u).sub
      ((pressure_primitive hF ha (pos_interval ha hb hp)).const_mul v)
  obtain ⟨p,hp,hc⟩ := Moving.secant hd
  have hp' := pos_interval ha hb hp
  refine ⟨p,hp,hp',?_⟩
  rw [intervalIntegral.integral_same,intervalIntegral.integral_same,mul_zero,mul_zero,sub_zero,
    sub_zero] at hc
  have h₀ : (b-a) * (u*H p - v*F p) = 0 := hc.symm.trans (sub_eq_zero.mpr (mul_comm u v))
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr he))
  rw [div_mul_eq_mul_div,eq_div_iff (h p hp').ne',mul_comm (F p)]
  exact hu

def endPrice (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) := price d f w p 1

def ratio (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  CenterLaw.full d f w p / endPrice d f w p

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem end_price_cont : ContinuousOn (endPrice d f w) (Ioi 0) :=
  price_cont hn hf hw continuousOn_id continuousOn_const (fun _ hp => hp)
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le)

theorem term_nonneg (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) : 0 ≤ term d f w p y := by
  have hl := (W_bounds hn hf hw hp hy).1
  have hj := ext_level hf hy
  rw [term,lineIntegral,intervalIntegral.integral_of_le hj.1,← integral_Ico_eq_integral_Ioc]
  refine setIntegral_nonneg measurableSet_Ico (fun x hx => ?_)
  exact mul_nonneg (cutWeight_mem hl (inside_closed hj hx).2.le).1
    (extended_bounds hf hw hp (inside_closed hj hx)).1

theorem end_price_pos (hp : 0 < p) : 0 < endPrice d f w p := by
  have hj := right_mem_Icc.mpr (hf.level low_band).2.le
  rw [endPrice,price,correction_one]
  exact add_pos_of_nonneg_of_pos (term_nonneg hn hf hw hp hj)
    (add_pos (scaled_pos hn) (div_pos hn.1 (mul_pos two_pos (W_bounds hn hf hw hp hj).1)))

end ShiftMode

end PeriodicFronts
