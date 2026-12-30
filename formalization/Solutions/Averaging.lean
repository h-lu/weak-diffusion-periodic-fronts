module
public import Solutions.ArrivalRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The averaged equation at every real diffusion time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ : ℝ} {w : ℝ → ℝ}

theorem SampleLimit.averaged (h : SampleLimit A W k M G) (hs : floorS d < sLow)
    (hw : Speed w) : Averaged w G := by
  obtain ⟨a,b,ht,hm⟩ := h.legal.visits
  intro τ
  have hv := h.valid τ
  refine ⟨hv.travel_pos hw,hv.travel_integrable hw,fun y hy =>
    ⟨hv.mean_integrable hw hy,hm.deriv (h.values hy) ?_⟩⟩
  intro j hj l hl
  have hu : SampleTurn (A.along j) W τ (fun i => a (j i) (l i)) (fun i => b (j i) (l i))
      (fun i => a (j i) (l i+1)) := ⟨fun i => ht _ _,hl⟩
  exact hu.secant (h.reindex hj) hs hw hy

theorem Plan.Occurs.extract (h : Occurs d G) (hs : floorS d < sLow) :
    ∃ (A : Sample d) (W : Window) (k M : ℝ) (H : ℝ → Shape),
      SampleLimit A W k M H ∧ ∀ t, SameShape (H t) (G t) := by
  obtain ⟨hg,W,A,hl,hp⟩ := h
  obtain ⟨i,hi,k,M,H,h⟩ := hl.compact_readout hs
  exact ⟨_,_,_,_,_,h,h.tracks.same (hp.along hi) h.valid hg⟩

theorem Plan.Occurs.averaged (h : Occurs d G) (hs : floorS d < sLow)
    (hw : Speed w) : Averaged w G := by
  obtain ⟨_,_,_,_,_,hl,he⟩ := h.extract hs
  exact (hl.averaged hs hw).congr he

theorem averaging_goal : AveragingGoal :=
  fun d hs => ⟨averaging_compact d hs,fun _ hw _ h => h.averaged hs hw⟩

end PeriodicFronts
