module
public import Solutions.TrialPayoffTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the fixed graph derivative and differentiation of the entropy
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

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

variable (Γ : Frame d a b C w G) (h : SampleLimit A W k M G)
include Γ h

theorem path_edgeRate (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hL : ContinuousOn L S)
    (hp : ∀ e ∈ S, 0 < P e) (hl : ∀ e ∈ S, 0 < L e) :
    ContinuousOn (fun e => edgeRate d (path G (R e)) w (L e) (P e)) S :=
  oriented_cont (I := Ioi 0) (F := fun e p => optRate d (path G (R e)) w p 1)
    hL hP (fun _ he => pos_interval (hl _ he) (hp _ he))
    (path_optRate Γ.near h Γ.speed (lift_first hR (Ioi 0)) continuous_snd.continuousOn
      (fun _ he => he.2) (right_mem_Icc.mpr zero_le_one))

theorem path_speed_integral (hR : ContinuousOn R S) (hL : ContinuousOn L S) :
    ContinuousOn (fun e => ∫ y in levels,
      restSpeed d (path G (R e)) w (press (path G (L e)) w) y) S := by
  refine bounded_sections (F := fun e => restSpeed d (path G (R e)) w (press (path G (L e)) w))
    (path_restSpeed Γ h hR hL) ?_
  intro e he
  obtain ⟨K,hk,ht,_⟩ := exists_compact_subset isOpen_univ (mem_univ (R e))
  obtain ⟨U,hU⟩ := compact_majorant Γ h hk
  refine ⟨U,?_⟩
  filter_upwards [(hR e he).tendsto.eventually (eventually_mem_set.mpr
    (mem_interior_iff_mem_nhds.mp ht))] with u hu
  exact hU (R u) hu _ (Γ.graph (L u))

theorem saddleRate_cont :
    ContinuousOn (Function.uncurry (saddleRate d G w)) (univ ×ˢ parameters a b) := by
  let I := (univ : Set ℝ) ×ˢ parameters a b
  have h₁ := continuous_fst.continuousOn (s := I)
  have h₂ := continuous_snd.fst.continuousOn (s := I)
  have h₃ := continuous_snd.snd.continuousOn (s := I)
  have hp := path_press h Γ.speed h₃ continuousOn_const (fun _ _ => zero_level)
  exact (path_edgeRate Γ h h₁ hp h₂ (fun _ _ => (Γ.graph _).positive zero_level)
    (fun _ he => (Γ.graph 0).lower.trans_le he.2.1.1)).add (path_speed_integral Γ h h₁ h₃)

omit Γ in
theorem entropy_rate (hn : Near d) (hw : Speed w) (t : ℝ) :
    HasDerivAt (fun u => (along d G w u).H)
      (payoffRate d (path G t) w (centerAt d G w t) (press (path G t) w)) t := by
  obtain ⟨a,b,C,Γ⟩ := frame_exists hn h hw
  exact H_deriv_of_saddle Γ h (fun u e he => payoff_time Γ h (Γ.graph e.2) he.1 u)
    (saddleRate_cont Γ h) t

end TrialFlow

end PeriodicFronts
