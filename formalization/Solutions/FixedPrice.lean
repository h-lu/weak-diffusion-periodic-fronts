module
public import Solutions.FixedWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One comparison pressure for both orders of the exterior lengths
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

theorem surplus (hp : 0 < p) (hq : 0 < q) (hc : mass f w q (capLength d) ≤ gap d)
    (hy : y ∈ Icc (f.z sLow) 1) (hu : widthEnd d f w p < (TrialFlow.trial d f w).W y p) :
    q * (mass f w q ((TrialFlow.trial d f w).W y p) - mass f w q (widthEnd d f w p)) ≤
      p * (mass f w p (1-y) - actualMass f (1-y)) := by
  have he := hu.trans_le (W_bounds hn hf hw hp hy).2.2
  have ht := price_order hn hf hw hp hq hc he
  refine (scaled_increment_anti hf hw hp ht.le (end_mem hn hf hw hp).1.le
    (W_short hn hf hw hp hy).2 hu.le).trans ?_
  rw [(end_free hn hf hw hp he).1,priced hn hf hw hp hy]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [min_le_right (mass f w p (capLength d))
    (mass f w p (1-y) + (gap d - actualMass f (1-y)))]

theorem deficit (hp : 0 < p) (hq : 0 < q) (hc : mass f w q (capLength d) ≤ gap d)
    (hy : y ∈ Ico (f.z sLow) 1) (hu : (TrialFlow.trial d f w).W y p < widthEnd d f w p) :
    mass f w q (widthEnd d f w p) - mass f w q ((TrialFlow.trial d f w).W y p) ≤
      actualMass f (1-y) - mass f w q (1-y) := by
  have hy' := Ico_subset_Icc_self hy
  have hv : y ∈ levels := ⟨(hf.level low_band).1.trans hy.1,hy.2⟩
  have he := mass_free hn hf hw hp hy' (hu.trans_le (end_cap hn hf hw hp))
  have hs := short_strip (Ioc_subset_Icc_self (W_short hn hf hw hp hy'))
  have ht := short_strip (Ioc_subset_Icc_self (end_mem hn hf hw hp))
  rcases le_total p q with h|h
  · refine (increment_anti hf hw hp h hs ht hu.le).trans ?_
    rw [he,mass_end hn hf hw hp]
    linarith only [(mass_anti hf hw (strip_of_level hv)).antitoneOn hp hq h,
      min_le_right (mass f w p (capLength d)) (gap d)]
  have hi := increment_anti hf hw hq h (Ioo_subset_Ico_self (strip_of_level hv)) hs
    (W_bounds hn hf hw hp hy').2.1
  have hm := (mass_inc hf hw hq).monotoneOn ht (short_strip (cap_mem hn))
    (end_cap hn hf hw hp)
  linarith only [hi,he,hm,hc]

end FixedTail

end PeriodicFronts
