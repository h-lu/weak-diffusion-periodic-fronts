module
public import Solutions.TrialFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parameter integrals between arbitrary continuous pressure endpoints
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


theorem slide (F : ℝ → ℝ) (a b : ℝ) :
    (∫ p in a..b, F p) = ∫ u in (0:ℝ)..b-a, F (a+u) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

theorem interpolate_mem (a b : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    a+(b-a)*x ∈ uIcc a b := by
  have h := scaled_mem (b-a) hx
  rcases le_total a b with hu|hu
  · rw [uIcc_of_le hu]
    rw [uIcc_of_le (sub_nonneg.mpr hu)] at h
    exact ⟨le_add_of_nonneg_right h.1,by linarith only [h.2]⟩
  rw [uIcc_of_ge hu]
  rw [uIcc_of_ge (sub_nonpos.mpr hu)] at h
  exact ⟨by linarith only [h.1],add_le_of_nonpos_right h.2⟩

theorem oriented_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {I : Set ℝ} {F : E → ℝ → ℝ} {L R : E → ℝ}
    (hL : ContinuousOn L S) (hR : ContinuousOn R S) (hm : ∀ e ∈ S, uIcc (L e) (R e) ⊆ I)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) :
    ContinuousOn (fun e => ∫ x in L e..R e, F e x) S := by
  refine (cont_primitive (F := fun e u => F e (L e+u)) (hR.sub hL) ?_).congr
    (fun _ _ => slide _ _ _)
  have hl := hL.comp (s := S ×ˢ Icc (0:ℝ) 1) continuous_fst.continuousOn (fun _ h => h.1)
  have hr := hR.comp (s := S ×ˢ Icc (0:ℝ) 1) continuous_fst.continuousOn (fun _ h => h.1)
  exact hc.comp (continuous_fst.continuousOn.prodMk (hl.add ((hr.sub hl).mul
    continuous_snd.continuousOn))) (fun u h => ⟨h.1,hm _ h.1 (interpolate_mem _ _ h.2)⟩)

theorem pos_interval (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi (0:ℝ) :=
  ordConnected_Ioi.uIcc_subset ha hb

theorem energy_eq (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :
    (trial d f w).energy y = ∫ p in center d f w..press f w y, integrand d f w y p := rfl

theorem energy_cont (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    ContinuousOn (trial d f w).energy levels := by
  refine oriented_cont (I := Ioi 0) (L := fun _ => center d f w) (R := press f w)
    (F := integrand d f w) continuousOn_const (press_cont hf hw)
    (fun _ hy => pos_interval (center_pos hn hf hw) (press_pos hf hw hy)) ?_
  exact integrand_cont hn hf hw continuous_fst.continuousOn continuous_snd.continuousOn
    (fun _ h => h.1) (fun _ h => h.2)

end TrialFlow

end PeriodicFronts
