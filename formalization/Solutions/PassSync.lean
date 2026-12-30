module
public import Solutions.PassGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Existence and continuity of the common time change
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

theorem match_cont {S R : Set ℝ} (hk : IsCompact R) (hf : ContinuousOn f S)
    (hg : ContinuousOn g R) (hi : InjOn g R) (hm : MapsTo h S R)
    (he : ∀ t ∈ S, g (h t) = f t) : ContinuousOn h S := by
  letI := isCompact_iff_compactSpace.mp hk
  have hb := (hg.domRestrict.isClosedEmbedding hi.injective).isEmbedding
  have hc : Continuous (hm.restrict h S R) := by
    apply hb.continuous_iff.mpr
    exact hf.domRestrict.congr (fun t => (he t.val t.property).symm)
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hc)

/-- A time change with the two prescribed matching rules. -/
structure Sync (U T : Arc) (a e : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc U.start U.stop)
  strict : StrictMonoOn f (Icc U.start U.stop)
  start : f U.start = T.start
  join : f a = e
  stop : f U.stop = T.stop
  phase : ∀ t ∈ Icc U.start a, T.phase e (f t) = U.phase a t
  field : ∀ t ∈ Icc a U.stop, T.x (f t) = U.x t

theorem sync (p' : Route m η U a b c) (q' : Route m η T e j o) :
    ∃ f, Sync U T a e f := by
  let f := Function.invFunOn (T.gauge e) (Icc T.start T.stop) ∘ U.gauge a
  have he (t : ℝ) (ht : t ∈ Icc U.start U.stop) :
      f t ∈ Icc T.start T.stop ∧ T.gauge e (f t) = U.gauge a t :=
    Function.invFunOn_pos (q'.onto (p'.gauge_range ht))
  have h₁ := match_cont isCompact_Icc p'.cont q'.cont q'.strict.injOn
    (show MapsTo f (Icc U.start U.stop) (Icc T.start T.stop) from fun _ ht => (he _ ht).1)
    (fun _ ht => (he _ ht).2)
  have h₂ : StrictMonoOn f (Icc U.start U.stop) := by
    intro s hs t ht h
    rw [← q'.strict.lt_iff_lt (he _ hs).1 (he _ ht).1,(he _ hs).2,(he _ ht).2]
    exact p'.strict hs ht h
  have ha := Ioo_subset_Icc_self p'.time
  have h₃ : f a = e := q'.strict.injOn (he _ ha).1 (Ioo_subset_Icc_self q'.time)
    ((he _ ha).2.trans (p'.join.trans q'.join.symm))
  refine ⟨f,h₁,h₂,?_,h₃,?_,?_,?_⟩
  · have h := he _ (left_mem_Icc.mpr p'.order.le)
    exact q'.strict.injOn h.1 (left_mem_Icc.mpr q'.order.le) (h.2.trans
      ((U.origin p'.time.1.le).trans (T.origin q'.time.1.le).symm))
  · have h := he _ (right_mem_Icc.mpr p'.order.le)
    exact q'.strict.injOn h.1 (right_mem_Icc.mpr q'.order.le) (h.2.trans
      (p'.last.trans q'.last.symm))
  · intro t ht
    have h := Icc_subset_Icc_right p'.time.2.le ht
    have hl := (h₂.monotoneOn h ha ht.2).trans_eq h₃
    rw [← T.left hl,← U.left ht.2]
    exact (he _ h).2
  intro t ht
  have h := Icc_subset_Icc_left p'.time.1.le ht
  have hu := h₃.symm.trans_le (h₂.monotoneOn ha h ht.1)
  have hh := (he _ h).2
  rw [q'.right hu,p'.right ht.1] at hh
  linarith only [hh]

theorem Sync.matched (hs : Sync (arc i P) (arc i Q) a e f) (hi : Side i) :
    Matched P Q a e f := by
  refine ⟨hs.cont,hs.strict,hs.start,hs.join,hs.stop,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← arc_phase hi P,← arc_phase hi Q]
    exact (hs.phase _ ht).symm
  exact (x_equal hi).mp (hs.field _ ht).symm

end Passage

end PeriodicFronts
