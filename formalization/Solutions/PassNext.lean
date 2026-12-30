module
public import Solutions.PassDeparture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The observation error at the next entry and the relative outgoing speed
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

def nextC (m C : ℝ) := 2*(200*preC m C+afterC m C)
def postC (m C : ℝ) := nextC m C/tailMin m

theorem nextC_pos (hm : 0 < m) (hC : 0 < C) : 0 < nextC m C := by
  have := preC_pos hm hC
  have := afterC_pos hm hC
  unfold nextC
  positivity

theorem postC_pos (hm : 0 < m) (hC : 0 < C) : 0 < postC m C :=
  div_pos (nextC_pos hm hC) (tailMin_pos hm)

namespace Estimate
variable (p' : Estimate m C M η ρ U T a b c e j o f)
include p'

theorem z_post (ht : t ∈ Icc b U.stop) :
    |gapZ U T f t| ≤ nextC m C*ρ^2*budget U T M := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p'.b_stop.le)
    p'.post_cont.abs
  have hn := abs_nonneg (gapZ U T f s)
  have hh := p'.gain_post hs hn (fun _ hu => hmax hu)
  have he := p'.z_quadratic (right_mem_Icc.mpr p'.fst.fold_time.1.le)
  have hd := mul_le_mul_of_nonneg_right p'.depart hn
  have hm := p'.fst.pos
  have hC := p'.const_pos
  have hM := mul_le_mul_of_nonneg_left p'.err_le
    (mul_nonneg (afterC_pos hm hC).le (sq_nonneg ρ))
  apply (show |gapZ U T f t| ≤ |gapZ U T f s| from hmax ht).trans
  unfold nextC
  linarith only [hh,he,hd,hM]

theorem next : |T.z T.stop-U.z U.stop| ≤ nextC m C*ρ^2*budget U T M := by
  have h := p'.z_post (right_mem_Icc.mpr p'.b_stop.le)
  rwa [gapZ,p'.stop] at h

theorem rate_out (ht : t ∈ Icc b U.stop) (hi : t ∈ Ioo a U.stop) :
    |1-deriv f t| ≤ postC m C*budget U T M := by
  have hp := p'.snd.h_pos (p'.after (Ioo_subset_Icc_self hi))
  have hm := p'.fst.pos
  have hC := p'.const_pos
  have hh := p'.snd.after_size p'.scale (p'.post ht)
  rw [p'.dright_eq hi,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hs := mul_nonneg (postC_pos hm hC).le p'.budget_nn
  apply (p'.z_post ht).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hs)
  have := tailMin_pos hm
  unfold postC
  exact le_of_eq (by field_simp)

omit p' in
theorem physical_next {P Q : Leg d} (hi : Side i)
    (h : Estimate m C M η ρ (arc i P) (arc i Q) a b c e j o f) :
    |sensor P.Y P.stop-sensor Q.Y Q.stop| ≤
      nextC m C*ρ^2*(|sensor P.Y P.start-sensor Q.Y Q.start|+M) := by
  have hh := h.next
  rw [z_gap hi,abs_sub_comm,physical_budget hi] at hh
  exact hh

end Estimate

end Passage

end PeriodicFronts
