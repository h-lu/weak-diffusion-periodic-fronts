module
public import Solutions.TrialRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure trial satisfying both frozen mass constraints
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


def capLength (d : ℝ) : ℝ := by
  classical
  exact if h : Near d then (Ceiling.radius h).exists.choose else 1

theorem cap_spec (hn : Near d) : capLength d ∈ Ioo (0:ℝ) 1 ∧
    |d|/width * capLength d ^ 2 = gap d * (1 - capLength d) := by
  rw [capLength,dif_pos hn]
  exact (Ceiling.radius hn).exists.choose_spec

def projects (d : ℝ) (f : Shape) (w : ℝ → ℝ) (q : ℝ) :=
  q ∈ press f w '' Icc 0 (f.z sLow) ∧
    ∀ y ∈ Icc 0 (f.z sLow), |q-center d f w| ≤ |press f w y-center d f w|

def project (d : ℝ) (f : Shape) (w : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ q, projects d f w q then h.choose else center d f w

def trial (d : ℝ) (f : Shape) (w : ℝ → ℝ) : Trial :=
  ⟨f,w,velocity f w,cross f w (gap d),raw d f w,capLength d,center d f w,project d f w⟩

theorem short_closed (hz : z ∈ levels) : Icc 0 z ⊆ levels :=
  fun _ h => ⟨h.1,h.2.trans_lt hz.2⟩

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem project_spec : projects d f w (project d f w) := by
  have hz := hf.level low_band
  have h : ∃ q, projects d f w q := by
    obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.1)
      (((press_cont hf hw).mono (short_closed hz)).sub (continuousOn_const (c := center d f w))).abs
    exact ⟨_,⟨x,hx,rfl⟩,fun _ hy => hm hy⟩
  rw [project,dif_pos h]
  exact h.choose_spec

theorem project_pos : 0 < project d f w := by
  obtain ⟨x,hx,he⟩ := (project_spec hf hw).1
  exact (press_pos hf hw (short_closed (hf.level low_band) hx)).trans_eq he

include hn

omit hw in
theorem cap_exterior : 1 - f.z sLow ≤ capLength d :=
  Ceiling.exterior hn hf (cap_spec hn).1 (cap_spec hn).2

theorem trial_matches : (trial d f w).Matches d w f := by
  refine ⟨rfl,rfl,center_pos hn hf hw,Ceiling.crossing_interior hn hf low_band,
    (cap_spec hn).1,(cap_spec hn).2,cap_exterior hn hf,actual_inside hf,actual_outside hf,
    (center_cross hn hf hw).1,center_mass hn hf hw,(project_spec hf hw).1,
    (project_spec hf hw).2,fun y hy => ⟨press_pos hf hw hy,recover_low hf hw hy⟩,?_⟩
  intro p hp
  have hz := cross_mem hf hw hn.1 hp
  have hl : 1-cross f w (gap d) p ∈ strip := ⟨sub_nonneg.mpr hz.2.le,by linarith [hz.1]⟩
  refine ⟨hz,(mass_eq _ _ _ hl).symm.trans (cross_mass hf hw hn.1 hp),?_,?_⟩
  · intro y hy
    have h := levels_open hy
    exact ⟨velocity_pos hf hw h hp,velocity_neg _ _ _ _,clock_Q hf hw h hp⟩
  · intro y hy
    have hh := raw_spec hf hw hp hy
    have hl' := strip_of_level (show y ∈ levels from ⟨(hf.level low_band).1.trans hy.1,hy.2⟩)
    refine ⟨hh.1,((mass_eq _ _ _ (Ioo_subset_Ico_self hh.1)).symm.trans hh.2).trans ?_⟩
    rw [mass_eq _ _ _ (Ioo_subset_Ico_self hl')]
    rfl

end TrialFlow

end PeriodicFronts
