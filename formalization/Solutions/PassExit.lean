module
public import Solutions.PassAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The error at the end of the landing interval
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

def exitC (m C : ℝ) := 300*penalty m C

theorem exitC_pos (hm : 0 < m) (hC : 0 < C) : 0 < exitC m C :=
  mul_pos (by norm_num) (penalty_pos hm hC)

namespace Comparison
variable (p' : Comparison m C M η U T a b c e j o f)
include p'

theorem line_at_exit (hs : η ≤ m/100000) (hi : |i| = 1)
    (he : i*(T.z e-U.z a) = exitErr U T a e) :
    line m C (total U T a e M) (exitErr U T a e) η 1 ≤ 0 := by
  obtain ⟨s,ht,ht'⟩ := p'.fst.midpoint
  let g := fun t => line m C (total U T a e M) (exitErr U T a e) η (U.phase a t)
  let h := fun t => i*gapX U T f t
  have hm := p'.fst.pos
  have hC := p'.const_pos
  have hη := p'.fst.relax
  have hg (t : ℝ) := line_deriv m C (total U T a e M) (exitErr U T a e) η
    (p'.fst.dphase t)
  have hc : ContinuousOn h (Icc s a) := continuousOn_const.mul
    (p'.gapX_cont.mono (Icc_subset_Icc ht.1.le p'.fst.time.2.le))
  have ha : g s ≤ h s := by
    have hx := p'.x_early hs (Ioo_subset_Icc_self ht)
    have hh : |h s| ≤ sizeX m C*total U T a e M := by
      unfold h
      rw [abs_mul,hi,one_mul]
      exact hx
    unfold g
    rw [ht']
    exact (line_half hm hC hη p'.total_nn p'.exit_le).trans (abs_le.mp hh).1
  have hend : h a = 0 := by
    unfold h gapX
    rw [p'.join,p'.fst.hit,p'.snd.hit,sub_self,mul_zero]
  suffices g a ≤ h a by simpa only [hend,g,p'.fst.phase_end] using this
  refine under ht.2.le (f := g) (fun t _ => (hg t).continuousAt.continuousWithinAt) hc ha ?_
  intro t hu hx
  have hj : t ∈ Ioo U.start a := ⟨ht.1.trans hu.1,hu.2⟩
  have hk := Ioo_subset_Icc_self hj
  have hl : 1/2 ≤ U.phase a t :=
    ht'.symm.trans_le (p'.fst.phase_inc.monotoneOn (Ioo_subset_Icc_self ht) hk hu.1.le)
  refine ⟨_,_,hg t,(p'.dgapX hj).const_mul i,?_⟩
  have hh := line_rate hm hC hη p'.total_nn (exit_nn U T a e)
    (p'.fst.phase_range hk).2 (p'.slopes hk) hx.le (p'.z_tilt hk hi he)
    (p'.late_error hs hj hl hi) (p'.fst.phase_rate hk)
  apply hh.trans
  unfold h
  exact le_of_eq (by ring)

theorem exit_provisional (hs : η ≤ m/100000) :
    exitErr U T a e ≤ exitC m C * η * total U T a e M := by
  obtain ⟨i,hi,he⟩ := orient (T.z e-U.z a)
  have hh := p'.line_at_exit hs hi he
  unfold line at hh
  unfold exitC
  linarith only [hh]

theorem absorb (hs : η ≤ m/100000) (hsmall : exitC m C * η ≤ 1/2) :
    total U T a e M ≤ 2*budget U T M := by
  have he := (p'.exit_provisional hs).trans (mul_le_mul_of_nonneg_right hsmall p'.total_nn)
  unfold total at he
  unfold total budget
  linarith only [he]

theorem exit_bound (hs : η ≤ m/100000) (hsmall : exitC m C * η ≤ 1/2) :
    exitErr U T a e ≤ 2*exitC m C*η*budget U T M := by
  have hp := mul_pos (exitC_pos p'.fst.pos p'.const_pos) p'.fst.relax
  apply (p'.exit_provisional hs).trans
  linarith only [mul_le_mul_of_nonneg_left (p'.absorb hs hsmall) hp.le]

end Comparison

end Passage

end PeriodicFronts
