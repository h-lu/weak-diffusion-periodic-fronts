module
public import Solutions.TrialOptPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The remaining spatial primitive and its derivative along a pressure graph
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

def remainder (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  optValue d f w p 1 - optValue d f w p y

def restRate (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  optRate d f w p 1 - optRate d f w p y

def restIntegral (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) (y : ℝ) :=
  ∫ p in c..P y, remainder d f w y p

def row (d : ℝ) (f : Shape) (w : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) (y : ℝ) :=
  ∫ p in c..P y, integrand d f w y p

def restTerm (d : ℝ) (f : Shape) (w : ℝ → ℝ) (P : ℝ → ℝ) (y : ℝ) :=
  remainder d f w y (P y) * deriv P y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem remainder_bound (ha : 0 < a) (hb : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hy : y ∈ levels) :
    |remainder d f w y p| ≤ bound d a * (1-y) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hy.2.le)]
  exact opt_incr_bound hn hf hw ha hb hp (level_interval hy) (right_mem_Icc.mpr zero_le_one)

theorem remainder_cont :
    ContinuousOn (Function.uncurry (remainder d f w)) (levels ×ˢ Ioi (0:ℝ)) :=
  ((opt_one_cont hn hf hw).comp (s := levels ×ˢ Ioi (0:ℝ)) continuous_snd.continuousOn (fun _ he => he.2)).sub
    (opt_joint (S := levels ×ˢ Ioi (0:ℝ)) hn hf hw continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ he => he.1) (fun _ he => he.2))

theorem remainder_deriv (hy : y ∈ Ioo (0:ℝ) 1) (hp : 0 < p) :
    HasDerivAt (fun x => remainder d f w x p) (-integrand d f w y p) y :=
  (opt_space hn hf hw hp hy).const_sub _

theorem rest_deriv {P : ℝ → ℝ} (hc : 0 < c) (hP : ContinuousOn P levels)
    (hp : ∀ x ∈ levels, 0 < P x) (hy : y ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt P (deriv P y) y) :
    HasDerivAt (restIntegral d f w c P)
      (restTerm d f w P y - row d f w c P y) y := by
  have hi : Ioo (0:ℝ) 1 ⊆ levels := Ioo_subset_Ico_self
  have hm : ContinuousOn (fun u : ℝ × ℝ => integrand d f w u.1 u.2)
      (Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) :=
    integrand_cont hn hf hw continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ he => hi he.1) (fun _ he => he.2)
  refine (moving_pressure (F := remainder d f w) (D := fun y p => -integrand d f w y p)
    isOpen_Ioo ordConnected_Ioo hy hc (fun _ hx => at_section (remainder_cont hn hf hw) (hi hx))
    hm.neg (fun _ hx _ hq => remainder_deriv hn hf hw hx hq) (hP.mono hi)
    (fun _ hx => hp _ (hi hx)) hd).congr_deriv ?_
  rw [intervalIntegral.integral_neg,restTerm,row]
  ring

end TrialFlow

end PeriodicFronts
