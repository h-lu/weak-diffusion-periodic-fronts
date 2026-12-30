module
public import Solutions.PassPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous strictly increasing coordinate over the whole leg
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

def Arc.gauge (U : Arc) (a t : ℝ) := if t ≤ a then U.phase a t else 1+(U.x t-mark)

theorem Arc.left (U : Arc) (ht : t ≤ a) : U.gauge a t = U.phase a t :=
  if_pos ht

theorem Arc.origin (U : Arc) (ha : U.start ≤ a) : U.gauge a U.start = 0 := by
  rw [U.left ha,U.phase_start]

namespace Route
variable (p' : Route m η U a b c)
include p'

theorem join : U.gauge a a = 1 := by rw [U.left le_rfl,p'.phase_end]

theorem right (ht : a ≤ t) : U.gauge a t = 1+(U.x t-mark) := by
  rcases ht.eq_or_lt with rfl|hlt
  · rw [p'.join,p'.hit,sub_self,add_zero]
  exact if_neg (not_le.mpr hlt)

theorem last : U.gauge a U.stop = 1+(edge-mark) := by
  rw [p'.right p'.time.2.le,p'.endX]

theorem cont : ContinuousOn (U.gauge a) (Icc U.start U.stop) := by
  have hl : ContinuousOn (U.gauge a) (Icc U.start a) :=
    p'.phase_cont.continuousOn.congr (fun _ ht => U.left ht.2)
  have hu : ContinuousOn (U.gauge a) (Icc a U.stop) :=
    (continuous_const.add (p'.cx.sub continuous_const)).continuousOn.congr
      (fun _ ht => p'.right ht.1)
  rw [← Icc_union_Icc_eq_Icc p'.time.1.le p'.time.2.le]
  exact hl.union_of_isClosed hu isClosed_Icc isClosed_Icc

theorem strict : StrictMonoOn (U.gauge a) (Icc U.start U.stop) := by
  have h₁ : StrictMonoOn (U.gauge a) (Icc U.start a) := by
    intro s hs t ht hst
    rw [U.left hs.2,U.left ht.2]
    exact p'.phase_inc hs ht hst
  have h₂ : StrictMonoOn (U.gauge a) (Icc a U.stop) := by
    intro s hs t ht hst
    rw [p'.right hs.1,p'.right ht.1]
    linarith only [p'.increasing_field hs ht hst]
  intro s hs t ht hst
  rcases le_total t a with h|h
  · exact h₁ ⟨hs.1,hst.le.trans h⟩ ⟨ht.1,h⟩ hst
  rcases le_total a s with e|e
  · exact h₂ ⟨e,hs.2⟩ ⟨h,ht.2⟩ hst
  rcases e.eq_or_lt with e|e
  · exact h₂ ⟨e.ge,hs.2⟩ ⟨h,ht.2⟩ hst
  exact (h₁ ⟨hs.1,e.le⟩ (right_mem_Icc.mpr p'.time.1.le) e).trans_le
    (h₂.monotoneOn (left_mem_Icc.mpr p'.time.2.le) ⟨h,ht.2⟩ h)

theorem gauge_range (ht : t ∈ Icc U.start U.stop) :
    U.gauge a t ∈ Icc (0:ℝ) (1+(edge-mark)) := by
  rw [← U.origin p'.time.1.le,← p'.last]
  exact ⟨p'.strict.monotoneOn (left_mem_Icc.mpr p'.order.le) ht ht.1,
    p'.strict.monotoneOn ht (right_mem_Icc.mpr p'.order.le) ht.2⟩

theorem onto (hx : x ∈ Icc (0:ℝ) (1+(edge-mark))) :
    ∃ t ∈ Icc U.start U.stop, U.gauge a t = x := by
  apply intermediate_value_Icc p'.order.le p'.cont
  rwa [U.origin p'.time.1.le,p'.last]

end Route

end Passage

end PeriodicFronts
