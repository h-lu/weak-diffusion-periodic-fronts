module
public import Solutions.TraceDualRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linearity on traces and the action on a reflected pressure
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

open Sweep
variable {U V : ℝ → ℝ}

def pairing (f : Shape) (w : ℝ → ℝ) (v : ℝ) (S : Test) :=
  response f w v (fun x => gram (f.z sLow) S (probe (f.z sLow) x))

theorem response_eqOn (hf : f.Valid d) (w : ℝ → ℝ) (v : ℝ)
    (he : EqOn U V (Icc 0 (f.z sLow))) :
    response f w v U = response f w v V := by
  unfold response action
  congr 1
  exact Moving.form_congr w (fun s hs =>
    congrArg (centeredProfile f w v s * ·) (he (crossing_mem hf hs)))

theorem response_scale (f : Shape) (w U : ℝ → ℝ) (v a : ℝ) :
    response f w v (fun x => a*U x) = a * response f w v U := by
  unfold response action
  rw [← mul_div_assoc,← Moving.form_scale]
  simp only [obs,mul_left_comm _ a]

theorem response_sub (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hu : ContinuousOn U (Icc 0 (f.z sLow))) (hV : ContinuousOn V (Icc 0 (f.z sLow))) :
    response f w v (fun x => U x - V x) = response f w v U - response f w v V := by
  have he : obs f (fun x => U x - V x) = fun s => U (f.z s) - V (f.z s) := rfl
  rw [response,he,action_sub hf hw hv (at_crossings hf hu) (at_crossings hf hV),sub_div]
  rfl

theorem pairing_step (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (x y : ℝ) :
    pairing f w v (stepTest (f.z sLow) x y) =
      pairing f w v (probe (f.z sLow) x) - pairing f w v (probe (f.z sLow) y) := by
  have hz := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  unfold pairing
  rw [← response_sub hf hw hv (col_cont hz hp _) (col_cont hz hp _)]
  apply response_eqOn hf
  intro t _
  dsimp only
  rw [gram_comm,gram_step hz,gram_comm _ (probe _ t),gram_comm _ (probe _ t)]

theorem response_reflect (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hu : Smooth U) (he : U (f.z sLow) = 0) (S : Test) :
    response f w v (reflected (f.z sLow) U S) =
      2*read (f.z sLow) U S*response f w v U - cost U (f.z sLow)*pairing f w v S := by
  have hz := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  unfold pairing
  rw [← response_scale,← response_scale,← response_sub
    (U := fun x => 2*read (f.z sLow) U S*U x)
    (V := fun x => cost U (f.z sLow)*gram (f.z sLow) S (probe (f.z sLow) x)) hf hw hv
    (continuousOn_const.mul (hu.cont.mono (shorter hz)))
    (continuousOn_const.mul (col_cont hz hp _))]
  exact response_eqOn hf _ _ (fun _ hx => reflect_eq hu hz he S hx)

theorem response_field (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hy : y ∈ levels) :
    response f w (TrialFlow.velocity f w y p) (field f w) =
      (TrialFlow.trial d f w).response p y := by
  rw [response_action hf hw hp hy,response]
  congr 1
  unfold action
  exact Moving.form_congr w (fun s hs => congrArg
    (centeredProfile f w (TrialFlow.velocity f w y p) s * ·) (field_signal hf w hs))

end TraceCost

end PeriodicFronts
