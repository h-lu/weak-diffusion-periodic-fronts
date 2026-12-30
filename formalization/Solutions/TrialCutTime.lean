module
public import Solutions.TrialActualRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The time derivative of a spliced integral at every fixed positive width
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

def cutValue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y l : ℝ) :=
  trialPart f w p l y + actualPart f l y - scaledMass d - gap d / (2*l)

def cutRate (f : Shape) (w : ℝ → ℝ) (p y l : ℝ) :=
  accumulated f w p l y + actualRate f w l y

variable (h : SampleLimit A W k M G) (hw : Speed w)
include h hw

theorem cut_time (hl : floorS d < sLow) (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1)
    (t : ℝ) (hL : 0 < l) :
    HasDerivAt (fun u => cutValue d (path G u) w p y l) (cutRate (path G t) w p y l) t :=
  (((trialPart_time h hl hw hp hL hy t).fun_add (actualPart_time h hl hw hL hy t)).sub_const
    (scaledMass d)).sub_const _

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

theorem path_cutRate (hR : ContinuousOn R S) (hP : ContinuousOn P S) (hL : ContinuousOn L S)
    (hp : ∀ e ∈ S, 0 < P e) (hl : ∀ e ∈ S, 0 < L e) (hy : y ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => cutRate (path G (R e)) w (P e) y (L e)) S := by
  have ht := path_accumulated h hw hR hP hL continuousOn_const hp hl (fun _ _ => hy)
  rcases hy.2.eq_or_lt with rfl|he
  · simp only [cutRate,actualRate,ite_true,add_zero]
    exact ht
  exact ht.add (path_actualRate h hw hR hL hl continuousOn_const (fun _ _ => ⟨hy.1,he⟩))

theorem path_cutRate_levels (hR : ContinuousOn R S) (hP : ContinuousOn P S)
    (hY : ContinuousOn Y S) (hL : ContinuousOn L S) (hp : ∀ e ∈ S, 0 < P e)
    (hy : ∀ e ∈ S, Y e ∈ levels) (hl : ∀ e ∈ S, 0 < L e) :
    ContinuousOn (fun e => cutRate (path G (R e)) w (P e) (Y e) (L e)) S :=
  (path_accumulated h hw hR hP hL hY hp hl (fun _ he => level_interval (hy _ he))).add
    (path_actualRate h hw hR hL hl hY hy)

end TrialFlow

end PeriodicFronts
