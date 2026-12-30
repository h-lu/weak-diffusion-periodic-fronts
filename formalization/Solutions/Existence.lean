module
public import Solutions.SectionWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Existence with least period, a single circuit and vanishing arrival errors
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {δ : ℝ}

/-- The same window can be used for the limit-set theorem and the constructed orbit. -/
def returnWindow (d ε η δ : ℝ) :=
  ∀ W : Window, W.short ≤ 1/40 → legTime d (itineraryBound d)+1 ≤ W.long →
    δ ≤ W.error ε η → ∀ Y : ℝ → X d, ∀ T, ClosedTurn ε η Y T → FirstReturn W ε η Y T

theorem return_window_small (d : ℝ) (hs : floorS d < sLow) (hδ : 0 < δ) :
    Small fun u v => returnWindow d u v δ := by
  let γ := itineraryBound d
  have hγ : 0 < γ := itineraryBound_pos d
  obtain ⟨r,hr,hr'⟩ := door_size (lt_min (show 0 < δ/20 by positivity)
    (show 0 < γ/4 by positivity))
  have h₁ : 20*r ≤ δ := by linarith [(lt_min_iff.mp hr.2).1]
  have h₂ := slab_small (hs.trans band_order).le hr.1 (by linarith [hr'.small])
  have h₃ := (visc_zero.const_mul 4).eventually_lt_const
    (show 4*0 < γ*separation d γ by rw [mul_zero]; exact mul_pos hγ (separation_pos d hγ))
  have hm : floorS d + 8*γ ≤ sLow - 20*r := by
    have hγ' : γ = (sLow-floorS d)/16 := ite_eq_left hs
    linarith only [hγ',(lt_min_iff.mp hr.2).2,hγ]
  apply small_iff.mpr
  filter_upwards [positive_params,h₂.ev,h₃,(fast_small hr.1).ev] with z hz hb hv hf
  intro W hshort hlong herr Y T hy
  have hi := hy.invariant hz.1 hz.2
  exact hy.first_return hz.1 hz.2
    (fun _ hu => hi.passages (hb _ hi) hr' hf hγ hm hv hu) hshort hlong (h₁.trans herr)

theorem shared_window (d : ℝ) (hs : floorS d < sLow) :
    ∃ W : Window, Small fun ε η => itineraryAt d ε η W ∧
      ∃ Y : ℝ → X d, ∃ T, FirstReturn W ε η Y T := by
  let A (u v e : ℝ) := enoughWindow d u v e ∧ returnWindow d u v e
  have hh : ∀ δ : ℝ, 0 < δ → Small fun u v => ∃ r ∈ Ioo (0:ℝ) δ, A u v r := by
    intro δ hδ
    exact ((itinerary_fixed d (half_pos hδ)).and (return_window_small d hs
      (half_pos hδ))).imp fun _ _ _ _ he => ⟨_,⟨half_pos hδ,half_lt_self hδ⟩,he⟩
  obtain ⟨e,he,he'⟩ := vanishing_choice (A := A) hh
  have hl := legTime_pos d (itineraryBound_pos d)
  let W : Window := ⟨1/40,legTime d (itineraryBound d)+1,e,by norm_num,by linarith,he⟩
  refine ⟨W,(he'.and (closed_turn_small d hs)).imp ?_⟩
  rintro u v _ _ ⟨⟨hi,hr⟩,Y,T,hY⟩
  exact ⟨hi W le_rfl le_rfl le_rfl,Y,T,hr W le_rfl le_rfl le_rfl Y T hY⟩

theorem existence_goal : ExistenceGoal := by
  intro d hs
  obtain ⟨W,hw⟩ := shared_window d hs
  exact ⟨W,hw.imp fun _ _ _ _ h => h.2⟩

end PeriodicFronts

