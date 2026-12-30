module
public import Solutions.TrialPathTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the constrained width and the selected derivative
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

variable (hn : Near d) (h : SampleLimit A W k M G) (hw : Speed w)
  (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hp : ∀ e ∈ S, 0 < P e)
include hn h hw hR hP hp

theorem path_width_levels (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => optWidth d (path G (R e)) w (P e) (Y e)) S :=
  path_W h hn hw hR hP hp ((path_z h hR).sup hY) (fun _ he => ⟨le_max_left _ _,
    max_lt ((path_curve h hw).valid _ |>.level low_band).2 (hy _ he).2⟩)

theorem path_width (hy : y ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => optWidth d (path G (R e)) w (P e) y) S := by
  rcases hy.2.eq_or_lt with rfl|he
  · have hc := (path_curve h hw).cross_cont hn.1 hR hP hp
    refine (continuousOn_const (c := capLength d) |>.inf
      ((continuousOn_const (c := (1:ℝ))).sub hc)).congr ?_
    intro e _
    dsimp only [Pi.sub_apply]
    rw [opt_outer _ _ _ _ (((path_curve h hw).valid _).level low_band).2.le,W_eq,raw_one]
  exact path_width_levels hn h hw hR hP hp continuousOn_const fun _ _ => ⟨hy.1,he⟩

theorem path_optRate (hy : y ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => optRate d (path G (R e)) w (P e) y) S :=
  path_cutRate h hw hR hP (path_width hn h hw hR hP hp hy) hp
    (fun _ he => (opt_mem hn ((path_curve h hw).valid _) hw (hp _ he) hy.2).1) hy

theorem path_optRate_levels (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => optRate d (path G (R e)) w (P e) (Y e)) S :=
  path_cutRate_levels h hw hR hP hY (path_width_levels hn h hw hR hP hp hY hy) hp hy
    (fun _ he => (opt_mem hn ((path_curve h hw).valid _) hw (hp _ he) (hy _ he).2.le).1)

end TrialFlow

end PeriodicFronts
