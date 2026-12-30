module
public import Solutions.PassSync
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Images of the two matching intervals including both transition times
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

structure Pair (m η : ℝ) (U T : Arc) (a b c e j o : ℝ) (f : ℝ → ℝ) : Prop
    extends Sync U T a e f where
  fst : Route m η U a b c
  snd : Route m η T e j o

namespace Pair
variable (p' : Pair m η U T a b c e j o f)
include p'

theorem maps (ht : t ∈ Icc U.start U.stop) : f t ∈ Icc T.start T.stop := by
  rw [← p'.start,← p'.stop]
  exact ⟨p'.strict.monotoneOn (left_mem_Icc.mpr p'.fst.order.le) ht ht.1,
    p'.strict.monotoneOn ht (right_mem_Icc.mpr p'.fst.order.le) ht.2⟩

theorem before (ht : t ∈ Icc U.start a) : f t ∈ Icc T.start e := by
  have hi := Icc_subset_Icc_right p'.fst.time.2.le ht
  exact ⟨(p'.maps hi).1,(p'.strict.monotoneOn hi (Ioo_subset_Icc_self p'.fst.time)
    ht.2).trans_eq p'.join⟩

theorem after (ht : t ∈ Icc a U.stop) : f t ∈ Icc e T.stop := by
  have hi := Icc_subset_Icc_left p'.fst.time.1.le ht
  exact ⟨p'.join.symm.trans_le (p'.strict.monotoneOn (Ioo_subset_Icc_self p'.fst.time)
    hi ht.1),(p'.maps hi).2⟩

theorem fold_eq : f b = j := by
  have hb : b ∈ Icc a U.stop := ⟨p'.fst.fold_time.1.le,
    (p'.fst.fold_time.2.trans p'.fst.bridge_time).le⟩
  refine p'.snd.increasing_field.injOn (p'.after hb) ⟨p'.snd.fold_time.1.le,
    (p'.snd.fold_time.2.trans p'.snd.bridge_time).le⟩ ?_
  rw [p'.field _ hb,p'.fst.fold_hit,p'.snd.fold_hit]

theorem bridge_eq : f c = o := by
  have hc : c ∈ Icc a U.stop := ⟨p'.fst.ac.le,p'.fst.bridge_time.le⟩
  refine p'.snd.increasing_field.injOn (p'.after hc) ⟨p'.snd.ac.le,p'.snd.bridge_time.le⟩ ?_
  rw [p'.field _ hc,p'.fst.bridge_hit,p'.snd.bridge_hit]

theorem b_stop : b < U.stop := p'.fst.fold_time.2.trans p'.fst.bridge_time

theorem b_mem : b ∈ Icc U.start U.stop :=
  ⟨(p'.fst.time.1.trans p'.fst.fold_time.1).le,p'.b_stop.le⟩

theorem pre (ht : t ∈ Icc a b) : f t ∈ Icc e j := by
  have hi := Icc_subset_Icc_right p'.b_stop.le ht
  exact ⟨(p'.after hi).1,(p'.strict.monotoneOn (Icc_subset_Icc_left p'.fst.time.1.le hi)
    p'.b_mem ht.2).trans_eq p'.fold_eq⟩

theorem post (ht : t ∈ Icc b U.stop) : f t ∈ Icc j T.stop := by
  have hi := Icc_subset_Icc_left p'.b_mem.1 ht
  exact ⟨p'.fold_eq.symm.trans_le (p'.strict.monotoneOn p'.b_mem hi ht.1),(p'.maps hi).2⟩

theorem first_part (ht : t ∈ Icc a c) : f t ∈ Icc e o := by
  have hi := Icc_subset_Icc_right p'.fst.bridge_time.le ht
  have hc : c ∈ Icc U.start U.stop :=
    ⟨(p'.fst.time.1.trans p'.fst.ac).le,p'.fst.bridge_time.le⟩
  exact ⟨(p'.after hi).1,(p'.strict.monotoneOn (Icc_subset_Icc_left p'.fst.time.1.le hi)
    hc ht.2).trans_eq p'.bridge_eq⟩

theorem last_part (ht : t ∈ Icc c U.stop) : f t ∈ Icc o T.stop := by
  have hc : c ∈ Icc U.start U.stop :=
    ⟨(p'.fst.time.1.trans p'.fst.ac).le,p'.fst.bridge_time.le⟩
  have hi := Icc_subset_Icc_left hc.1 ht
  exact ⟨p'.bridge_eq.symm.trans_le (p'.strict.monotoneOn hc hi ht.1),(p'.maps hi).2⟩

theorem ca (ht : t ∈ Ioo U.start U.stop) : ContinuousAt f t :=
  p'.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)

theorem rise_cont : ContinuousOn f (Icc U.start a) :=
  p'.cont.mono (Icc_subset_Icc_right p'.fst.time.2.le)

theorem field_cont : ContinuousOn f (Icc a U.stop) :=
  p'.cont.mono (Icc_subset_Icc_left p'.fst.time.1.le)

end Pair

end Passage

end PeriodicFronts
