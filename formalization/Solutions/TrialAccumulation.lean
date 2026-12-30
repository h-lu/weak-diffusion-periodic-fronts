module
public import Solutions.TrialCutIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the primitive of the signed response along a trajectory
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

variable (h : SampleLimit A W k M G) (hw : Speed w)
include h hw

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

theorem path_response (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => response (path G (R e)) w (P e) (Y e)) S :=
  response_time (G := G) (L := rescaled ∘ R) h hw (scale_cont.comp_continuousOn hR) hP hY hp (fun _ he => closed_mem (hy _ he))

theorem path_weighted (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hL : ContinuousOn L S)
    (hp : ∀ e ∈ S, 0 < P e) (hl : ∀ e ∈ S, 0 < L e) :
    ContinuousOn (fun u : E × ℝ => weighted (path G (R u.1)) w (P u.1) (L u.1) u.2)
      (S ×ˢ Icc (0:ℝ) 1) := by
  let I := Icc (0:ℝ) 1
  have hc := path_response h hw (lift_first hR I) (lift_first hP I)
    continuous_snd.continuousOn (fun _ he => hp _ he.1) (fun _ he => he.2)
  exact (continuousOn_const.inf ((continuousOn_const.sub continuous_snd.continuousOn).div
    (lift_first hL I) (fun _ he => (hl _ he.1).ne'))).mul hc

theorem path_accumulated (hR : ContinuousOn R S) (hP : ContinuousOn P S)
    (hL : ContinuousOn L S) (hY : ContinuousOn Y S) (hp : ∀ e ∈ S, 0 < P e)
    (hl : ∀ e ∈ S, 0 < L e) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => accumulated (path G (R e)) w (P e) (L e) (Y e)) S :=
  param_primitive (I := Icc (0:ℝ) 1) (F := fun e => weighted (path G (R e)) w (P e) (L e))
    hY (fun _ he => uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (hy _ he))
    (path_weighted h hw hR hP hL hp hl)

end TrialFlow

end PeriodicFronts
