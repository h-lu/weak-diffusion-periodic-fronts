module
public import Solutions.TrialDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the capped weight and the complete oriented integrand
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
  {P Y L : E → ℝ}

theorem Curve.raw_rule (hn : Near d) (h : Curve d w G)
    (hL : ContinuousOn L S) (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hR : ContinuousOn (fun e => actualMass (G (L e)) (1-Y e)) S)
    (hy : ∀ e ∈ S, Y e ∈ Icc ((G (L e)).z sLow) 1) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => raw d (G (L e)) w (Y e) (P e)) S := by
  have hm := h.mass_cont hL hP (continuousOn_const.sub hY) hp
    (fun _ he => end_level (ext_level (h.valid _) (hy _ he)))
  exact h.length_cont hL hP (hm.add (continuousOn_const.sub hR)) hp
    (fun _ he => raw_closed_pos hn (h.valid _) h.speed (hp _ he) (hy _ he))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem raw_cont (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => raw d f w (Y e) (P e)) S := by
  have hi : ContinuousOn (fun e => actualMass f (1-Y e)) S := by
    exact (end_cont hf).comp hY (fun _ he => ext_level hf (hy _ he))
  apply Curve.raw_rule (G := fun _ => f) (L := fun _ => 0) (Y := Y) (P := P)
    hn (constant_curve hf hw) continuousOn_const hY hP hi hy hp

theorem W_cont (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => (trial d f w).W (Y e) (P e)) S := by
  simp only [W_eq]
  exact continuousOn_const.inf (raw_cont hn hf hw hY hP hy hp)

theorem span_cont (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ≤ 1) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => spanAt d f w (Y e) (P e)) S :=
  (continuousOn_const.sub hY).sup (continuousOn_const.inf
    (raw_cont hn hf hw (continuousOn_const.sup hY) hP
      (fun _ he => project_level hf (hy _ he)) hp))

theorem factor_cont (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ levels) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => (trial d f w).factor (Y e) (P e)) S :=
  ((continuousOn_const.sub hY).div (span_cont hn hf hw hY hP (fun _ he => (hy _ he).2.le) hp)
    (fun _ he => (span_pos _ _ _ _ (hy _ he)).ne')).congr
    (fun _ he => factor_eq hn hf hw (hp _ he) (hy _ he))

def integrand (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  (trial d f w).factor y p * (velocity f w y p - low f y)

theorem integrand_cont (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ levels) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => integrand d f w (Y e) (P e)) S :=
  (factor_cont hn hf hw hY hP hy hp).mul
    (((constant_curve hf hw).vel (L := fun _ => 0) continuousOn_const hY hP
      (fun _ he => levels_open (hy _ he)) hp).sub ((low_cont hf).comp hY hy))

theorem integrand_p (hy : y ∈ levels) :
    ContinuousOn (integrand d f w y) (Ioi 0) :=
  integrand_cont hn hf hw continuousOn_const continuousOn_id (fun _ _ => hy) (fun _ he => he)

theorem integrand_int (hy : y ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (integrand d f w y) volume a b :=
  ((integrand_p hn hf hw hy).mono (ordConnected_Ioi.uIcc_subset ha hb)).intervalIntegrable

end TrialFlow

end PeriodicFronts
