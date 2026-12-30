module
public import Solutions.WeightedLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Low observations on a two-sided sequence of arrival times
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem chain_bracket {r : ℝ} {v : ℤ → ℝ} (hr : 0 < r)
    (hv : ∀ i, r ≤ v (i+1)-v i) (t : ℝ) : ∃ i : ℤ, t ∈ Ico (v i) (v (i+1)) := by
  have hm : Monotone (fun i : ℤ => v i - (i:ℝ)*r) := by
    apply monotone_int_of_le_succ
    intro i
    push_cast
    linarith only [hv i]
  let m := ⌊(t-v 0)/r⌋
  have hb : ∃ b : ℤ, ∀ z : ℤ, v z ≤ t → z ≤ b := by
    refine ⟨max m 0,fun z hz => ?_⟩
    rcases le_total z 0 with hl|hl
    · exact le_max_of_le_right hl
    apply le_max_of_le_left
    apply Int.le_floor.mpr
    rw [le_div_iff₀ hr]
    have he := hm hl
    push_cast at he
    linarith only [he,hz]
  have he : ∃ i, v i ≤ t := by
    refine ⟨min m 0,?_⟩
    have hi := hm (min_le_right m 0)
    have hj := (le_div_iff₀ hr).mp (Int.le_floor.mp (min_le_left m 0) :
      ((min m 0 : ℤ):ℝ) ≤ (t-v 0)/r)
    push_cast at hi hj
    linarith only [hi,hj]
  obtain ⟨i,hi,hi'⟩ := Int.exists_greatest_of_bdd hb he
  exact ⟨i,hi,lt_of_not_ge fun h => (lt_add_one i).not_ge (hi' _ h)⟩

theorem no_backward_growth {S : Set ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb : BddAbove S) (hg : ∀ x ∈ S, 0 < x → ∃ y ∈ S, (C+c)*x ≤ C*y)
    (hx : x ∈ S) : x ≤ 0 := by
  by_contra! ha
  have hs := le_csSup hb hx
  have hp := add_pos hC hc
  have hu : sSup S ≤ (C*sSup S)/(C+c) := by
    apply csSup_le ⟨_,hx⟩
    intro u hu
    rw [le_div_iff₀ hp,mul_comm]
    rcases le_or_gt u 0 with hn|hn
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le hn).trans
        (mul_nonneg hC.le (ha.le.trans hs))
    obtain ⟨v,hv,hm⟩ := hg u hu hn
    exact hm.trans (mul_le_mul_of_nonneg_left (le_csSup hb hv) hC.le)
  rw [le_div_iff₀ hp] at hu
  linarith only [hu,mul_pos hc (ha.trans_le hs)]

variable {W : Window} {v : ℤ → ℝ} {ℓ : ℝ}

theorem Plan.Visits.low_chain (hv : Visits W ε η Y) :
    ∃ v : ℤ → ℝ, ∀ i, v (i+1)-v i ∈ Icc W.short (2*W.long) ∧
      |sensor Y (v i)-sLow| ≤ W.error ε η := by
  obtain ⟨u,v,ht⟩ := hv
  refine ⟨v,fun i => ?_⟩
  obtain ⟨_,ha,_,_,_,_,_,_,_,_,_,he,_⟩ := ht i
  have hb := (ht (i+1)).1
  exact ⟨⟨by linarith only [W.pos,ha.1,hb.1],by linarith only [ha.2,hb.2]⟩,he⟩

structure LowChain (W : Window) (ℓ r : ℝ) (Y : ℝ → X d) (v : ℤ → ℝ) : Prop where
  steps : ∀ i, v (i+1)-v i ∈ Icc W.short (2*W.long)
  sensor : ∀ i, ∀ s ∈ Icc (v i) (v (i+1)), stateSensor (Y s)-ℓ ≤ 15*(s-v i)+r

theorem Plan.Visits.chain {r : ℝ} (hv : Visits W ε η Y) (h : Invariant ε η K)
    (hc : CompleteIn ε η K Y) (hf : ∀ p ∈ K, stateField p ∈ Icc (-2) 2)
    (he : W.error ε η+4*ε+(sLow-ℓ) ≤ r) : ∃ v, LowChain W ℓ r Y v := by
  obtain ⟨v,hh⟩ := hv.low_chain
  refine ⟨v,fun i => (hh i).1,fun i s hs => ?_⟩
  have hm := hc.physical_modulus h.visc h.relax hs.1 (fun t _ => hf (Y t) (hc.2 t).1)
  change sensor Y s - ℓ ≤ _
  linarith only [(abs_le.mp (hh i).2).2,(abs_le.mp hm).2,he]

end PeriodicFronts
