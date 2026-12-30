module
public import Solutions.TrialGraphMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the differentiated spatial terms at interior levels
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

theorem path_restRate (hR : ContinuousOn R S) (hP : ContinuousOn P S)
    (hY : ContinuousOn Y S) (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => restRate d (path G (R e)) w (Y e) (P e)) S :=
  (path_optRate Γ.near h Γ.speed hR hP hp (right_mem_Icc.mpr zero_le_one)).sub
    (path_optRate_levels Γ.near h Γ.speed hR hP hp hY hy)

theorem path_restSpeed (hR : ContinuousOn R S) (hL : ContinuousOn L S) :
    ContinuousOn (fun z : E × ℝ =>
      restSpeed d (path G (R z.1)) w (press (path G (L z.1)) w) z.2) (S ×ˢ levels) := by
  have hc := path_press h Γ.speed (lift_first hL levels) continuous_snd.continuousOn
    (fun _ he => he.2)
  have hd := path_grad h Γ.speed (lift_first hL levels) continuous_snd.continuousOn
    (fun _ he => he.2)
  exact (path_restRate Γ h (lift_first hR levels) hc continuous_snd.continuousOn
    (fun _ he => (Γ.graph _).positive he.2) (fun _ he => he.2)).mul hd

theorem speed_cont (t : ℝ) {Q : ℝ → ℝ} (hQ : PressureGraph a b C Q) :
    ContinuousOn (restSpeed d (path G t) w Q) levels :=
  (path_restRate Γ h (R := fun _ => t) continuousOn_const hQ.cont continuousOn_id
    (fun _ he => hQ.positive he) (fun _ he => he)).mul hQ.smooth

theorem speed_int (t : ℝ) {Q : ℝ → ℝ} (hQ : PressureGraph a b C Q) :
    IntegrableOn (restSpeed d (path G t) w Q) levels := by
  obtain ⟨U,hU⟩ := compact_majorant Γ h (isCompact_singleton (x := t))
  exact bounded_int (speed_cont Γ h t hQ) (fun _ hy => hU t rfl Q hQ _ hy)

end TrialFlow

end PeriodicFronts
