module
public import Solutions.TrialOptWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the observed tail for interior levels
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

theorem actual_split (hf : f.Valid d) (hy : y ∈ levels) :
    actualMass f (1-y) =
      2*(Green.after (low f) 0 - ∫ x in (0:ℝ)..y, (1-x)*low f x) := by
  rw [actual_level _ hy,Green.after,intervalIntegral.integral_of_le hy.1,
    ← integral_Ico_eq_integral_Ioc,ico_split hy.1 hy.2.le (low_int hf),add_sub_cancel_left]

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

variable (h : SampleLimit A W k M G) (hn : Near d) (hw : Speed w)
include h hn hw

theorem path_actualMass (hR : ContinuousOn R S) (hY : ContinuousOn Y S)
    (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => actualMass (path G (R e)) (1-Y e)) S := by
  have hc : Continuous (fun t => Green.after (low (path G t)) 0) :=
    continuous_iff_continuousAt.mpr (fun t => (after_time h hn.low hw zero_level t).continuousAt)
  have hi := path_low h (lift_first hR levels) continuous_snd.continuousOn fun _ hu => hu.2
  have hp := param_primitive (I := levels)
    (F := fun e x => (1-x)*low (path G (R e)) x) hY
    (fun _ he => ordConnected_Ico.uIcc_subset zero_level (hy _ he))
    (by simpa only [Function.uncurry,Pi.mul_apply,Pi.sub_apply] using!
      (((continuousOn_const (c := (1:ℝ))).sub continuous_snd.continuousOn).mul hi))
  refine (continuousOn_const (c := (2:ℝ)) |>.mul
    ((hc.comp_continuousOn hR).sub hp)).congr ?_
  exact fun e he => actual_split (h.valid (rescaled (R e))) (hy e he)

theorem path_W (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hp : ∀ e ∈ S, 0 < P e)
    (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ Ico ((path G (R e)).z sLow) 1) :
    ContinuousOn (fun e => (trial d (path G (R e)) w).W (Y e) (P e)) S := by
  simp only [W_eq]
  have hc := path_actualMass h hn hw hR hY fun _ he =>
    outer_mem ((path_curve h hw).valid _) (hy _ he)
  exact continuousOn_const.inf (Curve.raw_rule hn (path_curve h hw) hR hY hP hc
    (fun _ he => Ico_subset_Icc_self (hy _ he)) hp)

end TrialFlow

end PeriodicFronts
