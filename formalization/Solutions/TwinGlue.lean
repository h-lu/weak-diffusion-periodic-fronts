module
public import Solutions.TwinVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Gluing the time changes at all first arrivals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}
variable {P Q : Series d}

namespace Series.Legal
variable (hp : P.Legal W ε η)
include hp

theorem glue {F : ℤ → ℝ → ℝ}
    (hf : ∀ n, F n (P.hit (n+1)) = F (n+1) (P.hit (n+1))) :
    ∃ f, ∀ n, EqOn f (F n) (P.legSet n) := by
  choose index hi using hp.contains
  refine ⟨fun t => F (index t) t,fun n t ht => ?_⟩
  change F (index t) t = F n t
  have hu : t ∈ P.legSet (index t) := Ico_subset_Icc_self (hi t)
  rcases lt_trichotomy n (index t) with hl|he|hr
  · obtain ⟨ha,hb⟩ := hp.adjacent ht hu hl
    rw [ha] at hb ⊢
    rw [hb,hf n]
  · rw [he]
  exact False.elim ((hi t).2.not_ge ((hp.inc.monotone (show index t+1 ≤ n by omega)).trans ht.1))

theorem glue_cont (hc : ∀ n, ContinuousOn f (P.legSet n)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨n,hn⟩ := hp.contains t
  have hl := hp.inc (show n-1 < n by omega)
  have hu := hc (n-1)
  unfold legSet at hu
  rw [sub_add_cancel] at hu
  have hb : ContinuousOn f (Icc (P.hit (n-1)) (P.hit (n+1))) := by
    rw [← Icc_union_Icc_eq_Icc hl.le (hp.step n).le]
    exact hu.union_of_isClosed (hc n) isClosed_Icc isClosed_Icc
  exact hb.continuousAt (Icc_mem_nhds (hl.trans_le hn.1) hn.2)

end Series.Legal

theorem pair_congr {U T : Arc} (hp : Passage.Pair m η U T a b c e j o g)
    (he : EqOn f g (Icc U.start U.stop)) : Passage.Pair m η U T a b c e j o f := by
  refine ⟨⟨hp.cont.congr he,?_,?_,?_,?_,?_,?_⟩,hp.fst,hp.snd⟩
  · intro x hx y hy hxy
    rw [he hx,he hy]
    exact hp.strict hx hy hxy
  · exact (he (left_mem_Icc.mpr hp.fst.order.le)).trans hp.start
  · exact (he (Ioo_subset_Icc_self hp.fst.time)).trans hp.join
  · exact (he (right_mem_Icc.mpr hp.fst.order.le)).trans hp.stop
  · intro t ht
    rw [he (Icc_subset_Icc_right hp.fst.time.2.le ht),hp.phase t ht]
  intro t ht
  rw [he (Icc_subset_Icc_left hp.fst.time.1.le ht),hp.field t ht]

end Twin

end PeriodicFronts
