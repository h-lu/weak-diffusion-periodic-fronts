module
public import Solutions.FixedIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The mass at the endpoint and at every uncapped observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem mass_end (hp : 0 < p) :
    mass f w p (widthEnd d f w p) = min (mass f w p (capLength d)) (gap d) := by
  rw [widthEnd,priced hn hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)]
  simp only [sub_self,mass_zero,actualMass,Ioo_self,setIntegral_empty,mul_zero,sub_zero,zero_add]

theorem mass_free (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1)
    (hu : (TrialFlow.trial d f w).W y p < capLength d) :
    mass f w p ((TrialFlow.trial d f w).W y p) =
      mass f w p (1-y) + (gap d - actualMass f (1-y)) := by
  have hh := (mass_inc hf hw hp) (short_strip (Ioc_subset_Icc_self (W_short hn hf hw hp hy)))
    (short_strip (cap_mem hn)) hu
  rw [priced hn hf hw hp hy] at hh ⊢
  exact min_eq_right ((min_lt_iff.mp hh).resolve_left (lt_irrefl _)).le

theorem end_free (hp : 0 < p) (hu : widthEnd d f w p < capLength d) :
    mass f w p (widthEnd d f w p) = gap d ∧ gap d < mass f w p (capLength d) := by
  have hh := (mass_inc hf hw hp) (short_strip (Ioc_subset_Icc_self (end_mem hn hf hw hp)))
    (short_strip (cap_mem hn)) hu
  rw [mass_end hn hf hw hp] at hh ⊢
  have he := (min_lt_iff.mp hh).resolve_left (lt_irrefl _)
  exact ⟨min_eq_right he.le,he⟩

theorem price_order (hp : 0 < p) (hq : 0 < q)
    (hc : mass f w q (capLength d) ≤ gap d) (hu : widthEnd d f w p < capLength d) :
    p < q := by
  have hl := (end_free hn hf hw hp hu).2
  have hm : capLength d ∈ Ioo (0:ℝ) 2 :=
    ⟨(cap_spec hn).1.1,(short_strip (cap_mem hn)).2⟩
  exact (mass_anti hf hw hm).lt_iff_gt hq hp |>.mp (hc.trans_lt hl)

end FixedTail

end PeriodicFronts
