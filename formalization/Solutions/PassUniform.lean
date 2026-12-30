module
public import Solutions.PassNext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common constants for the two parts of the time change
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

def timeC (m C : ℝ) := 2*sizeRate m C+preC m C+postC m C

theorem timeC_pos (hm : 0 < m) (hC : 0 < C) : 0 < timeC m C := by
  have := sizeRate_pos hm hC
  have := preC_pos hm hC
  have := postC_pos hm hC
  unfold timeC
  positivity

namespace Estimate
variable (p' : Estimate m C M η ρ U T a b c e j o f)
include p'

theorem z_after (ht : t ∈ Icc a U.stop) :
    |gapZ U T f t| ≤ nextC m C*ρ^2*budget U T M := by
  rcases le_total t b with hl|hl
  · have hC := p'.const_pos
    have hm := p'.fst.pos
    have hh : 200*preC m C ≤ nextC m C := by
      unfold nextC
      linarith only [preC_pos hm hC,afterC_pos hm hC]
    exact (p'.z_quadratic ⟨ht.1,hl⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) p'.budget_nn)
  exact p'.z_post ⟨hl,ht.2⟩

theorem z_all (ht : t ∈ Icc U.start U.stop) :
    |gapZ U T f t|+M ≤ (2+nextC m C)*budget U T M := by
  have hp := (nextC_pos p'.fst.pos p'.const_pos).le
  have hh := mul_nonneg hp p'.budget_nn
  rcases le_total t a with hl|hl
  · linarith only [p'.z_le ⟨ht.1,hl⟩,hh]
  have hs := p'.scale.small
  have hd : ρ^2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_right p'.scale.pos.le hs).trans hs
  have hu := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hd) p'.budget_nn
  linarith only [p'.z_after ⟨hl,ht.2⟩,hu,p'.err_le,p'.budget_nn]

theorem rate_all (ht : t ∈ Ioo U.start U.stop) (hne : t ≠ a) :
    |1-deriv f t| ≤ timeC m C*budget U T M := by
  have hm := p'.fst.pos
  have hC := p'.const_pos
  have hl := sizeRate_pos hm hC
  have he := preC_pos hm hC
  have hu := postC_pos hm hC
  rcases lt_or_gt_of_ne hne with h|h
  · apply (p'.rate ⟨ht.1,h⟩).trans
    exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [he,hu]) p'.budget_nn
  have hi : t ∈ Ioo a U.stop := ⟨h,ht.2⟩
  rcases le_total t b with hh|hh
  · apply (p'.rate_pre ⟨h.le,hh⟩ hi).trans
    exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [hl,hu]) p'.budget_nn
  apply (p'.rate_out ⟨hh,ht.2.le⟩ hi).trans
  exact mul_le_mul_of_nonneg_right (by unfold timeC; linarith only [hl,he]) p'.budget_nn

end Estimate

def clockC (m C L : ℝ) := 2*exitC m C + L*(2+nextC m C)+timeC m C+nextC m C

theorem clockC_bounds (hm : 0 < m) (hC : 0 < C) (hL : 0 < L) :
    0 < clockC m C L ∧ 2*exitC m C ≤ clockC m C L ∧
    L*(2+nextC m C)+timeC m C ≤ clockC m C L ∧ nextC m C ≤ clockC m C L := by
  have hp : 0 < L*(2+nextC m C) := mul_pos hL (add_pos (by norm_num) (nextC_pos hm hC))
  unfold clockC
  exact ⟨by linarith only [hp,exitC_pos hm hC,timeC_pos hm hC,nextC_pos hm hC],
    by linarith only [hp,timeC_pos hm hC,nextC_pos hm hC],
    by linarith only [exitC_pos hm hC,nextC_pos hm hC],
    by linarith only [hp,exitC_pos hm hC,timeC_pos hm hC]⟩

theorem physical_rate (hp : Frame k K ε η P) (hq : Frame k K ε η Q) (hi : Side i)
    (h : Estimate m C M η ρ (arc i P) (arc i Q) a b c e j o f)
    (hm : ∀ t ∈ Icc P.start P.stop, size P Q t (f t) ≤ M)
    (ht : t ∈ Ioo P.start P.stop) (hne : t ≠ a) :
    |shift P.Q t-shift Q.Q (f t)|+|1-deriv f t| ≤
      (viewC k K*(2+nextC m C)+timeC m C)*(|sensor P.Y P.start-sensor Q.Y Q.start|+M) := by
  have hh := (hp.read t).data
  have hc := viewC_pos hh.pos hh.M_pos
  have ht' := Ioo_subset_Icc_self ht
  have hz := h.z_all ht'
  have hr := (hp.shifted hq hi (hm t ht')).trans (mul_le_mul_of_nonneg_left hz hc.le)
  rw [← physical_budget hi,add_mul,mul_assoc]
  exact add_le_add hr (h.rate_all ht hne)

end Passage

end PeriodicFronts
