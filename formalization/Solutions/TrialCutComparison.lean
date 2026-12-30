module
public import Solutions.TrialCutTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A comparison inequality for the spliced mass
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

def mixedMass (f : Shape) (w : ℝ → ℝ) (p y r : ℝ) :=
  mass f w p (1-min y (1-r)) - mass f w p (1-y) + actualMass f (1-max y (1-r))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem mass_piece (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc 0 y) :
    mass f w p (1-a) - mass f w p (1-y) =
      2*(∫ x in Ico a y, (1-x)*velocity f w x p) := by
  rw [end_trial _ _ _ (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1,ha.2.trans hy.2⟩),
    end_trial _ _ _ hy,ico_split ha.2 hy.2 ((weight_int hf hw hp).mono_set
      (Ico_subset_Ico_left ha.1))]
  ring

theorem cut_comparison (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1) (hl : 0 < l) (hr : r ∈ Ioc (0:ℝ) 1) :
    cutValue d f w p y l ≤ cutValue d f w p y r +
      (1/l-1/r)*(mixedMass f w p y r - gap d)/2 := by
  have ha : min y (1-r) ∈ Icc 0 y :=
    ⟨le_min hy.1 (sub_nonneg.mpr hr.2),min_le_left _ _⟩
  have hb : max y (1-r) ∈ Icc y 1 := ⟨le_max_left _ _,max_le hy.2 (sub_le_self _ hr.1.le)⟩
  have h₁ := cut_tangent (U := fun x => velocity f w x p)
    (fun _ hx => (velocity_pos hf hw (levels_open hx) hp).le) (weight_int hf hw hp)
    (fun _ => cut_trial_int hf hw hp) hl hr.1 le_rfl hy.2 ha
    (fun _ hx => hx.2.le.trans (min_le_right _ _)) (fun x hx => by
      rcases le_total y (1-r) with h|h
      · rw [min_eq_left h] at hx
        exact (not_lt.mpr hx.1 hx.2).elim
      rw [min_eq_right h] at hx
      exact hx.1)
  have h₂ := cut_tangent (actual_balance hf).pos (low_int hf)
    (fun _ => cut_actual_int hf) hl hr.1 hy.1 le_rfl hb (fun x hx => by
      rcases le_total y (1-r) with h|h
      · rw [max_eq_right h] at hx
        exact hx.2.le
      rw [max_eq_left h] at hx
      exact (not_lt.mpr hx.1 hx.2).elim)
    (fun _ hx => (le_max_right _ _).trans hx.1)
  rw [mixedMass,mass_piece hf hw hp hy ha,
    end_actual _ (show max y (1-r) ∈ Icc (0:ℝ) 1 from ⟨hy.1.trans hb.1,hb.2⟩)]
  unfold cutValue trialPart actualPart
  have hq (u : ℝ) : gap d / (2*u) = (1/u)*gap d/2 := by ring
  rw [hq,hq]
  linarith only [h₁,h₂]

end TrialFlow

end PeriodicFronts
