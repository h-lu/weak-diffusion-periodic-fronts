module
public import Solutions.TraceRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact secants and the signed rank coefficient for each interior row
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

theorem pressure_mean {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ uIcc a b, (∫ s in a..b, F s) = (b-a)*F p := by
  obtain ⟨p,hp,he⟩ := Moving.secant (D := F) (a := a) (b := b)
    (F := fun u => ∫ s in a..u, F s)
    (fun _ ht => pressure_primitive hc ha (pos_interval ha hb ht))
  rw [intervalIntegral.integral_same,sub_zero] at he
  exact ⟨p,hp,he⟩

theorem row_mean (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels) :
    ∃ p ∈ uIcc (project d f w) (press f w y),
      firstRow d f w y =
        (press f w y - project d f w) * (TrialFlow.trial d f w).response p y := by
  have hc : ContinuousOn (fun p => (TrialFlow.trial d f w).response p y) (Ioi 0) :=
    response_actual hf hw continuousOn_id continuousOn_const (fun _ ht => ht) (fun _ _ => hy)
  exact pressure_mean hc (project_pos hf hw) (press_pos hf hw hy)

def rowRate (f : Shape) (w : ℝ → ℝ) (x y p : ℝ) :=
  let v := velocity f w y p
  let z := f.z sLow
  dualRate f w v * √(separation z y x) + pairing f w v (stepTest z y x)

theorem row_rank (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w)
    (hy : y ∈ Icc 0 (f.z sLow)) :
    ∃ p ∈ uIcc (project d f w) (press f w y), 0 < p ∧
      2*firstRow d f w y ≤ (TrialFlow.trial d f w).Ni^2 * rowRate f w x y p := by
  have hi := shorter (hf.level low_band) hy
  obtain ⟨p,hp,hh⟩ := row_mean hf hw hi
  have h₀ : 0 < p := pos_interval (project_pos hf hw) (press_pos hf hw hi) hp
  refine ⟨p,hp,h₀,?_⟩
  rw [hh,← he,← mul_assoc]
  have ht := rank_step hn hf hw hr h₀ hi hy hx
  dsimp only at ht
  rw [rowRate,mul_add]
  exact sub_le_iff_le_add.mp (abs_le.mp ht).2

theorem rowRate_nonneg (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hy : y ∈ levels) (hp : 0 < p) (x : ℝ) : 0 ≤ rowRate f w x y p := by
  have hv := velocity_pos hf hw (levels_open hy) hp
  exact neg_le_iff_add_nonneg.mp (neg_le.mpr (abs_le.mp
    (pairing_bound hn hf hw hv (stepTest (f.z sLow) y x))).1)

end TraceCost

end PeriodicFronts
