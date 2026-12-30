module
public import Solutions.TraceLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An absolute rank inequality for the actual deviation and each trial response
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
variable {U : ℝ → ℝ}

theorem pairing_bound (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (S : Test) :
    |pairing f w v S| ≤ dualRate f w v * √(gram (f.z sLow) S S) :=
  (law_of_column (hf.level low_band)
    (Ceiling.crossing_interior hn hf low_band).1 S).response_rate hn hf hv hw

theorem rank (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hu : Smooth U)
    (he : U (f.z sLow) = 0) (S : Test) :
    |2*read (f.z sLow) U S*response f w v U - cost U (f.z sLow)*pairing f w v S| ≤
      cost U (f.z sLow) * (dualRate f w v * √(gram (f.z sLow) S S)) := by
  rw [← response_reflect hn hf hw hv hu he,mul_left_comm (cost _ _)]
  exact (law_of_reflection hu (hf.level low_band)
    (Ceiling.crossing_interior hn hf low_band).1 he S).response_rate hn hf hv hw

open TrialFlow

theorem rank_actual (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) (S : Test) :
    let v := velocity f w y p
    let b := TrialFlow.trial d f w
    |2*read (f.z sLow) (field f w) S*b.response p y - b.Ni^2*pairing f w v S| ≤
      b.Ni^2 * (dualRate f w v * √(gram (f.z sLow) S S)) := by
  have hh := rank hn hf hw (velocity_pos hf hw (levels_open hy) hp) (regularity hr)
    (field_end hf _) S
  rw [response_field hf hw hp hy,interior hf hr] at hh
  exact hh

theorem rank_point (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) (hx : x ∈ Icc 0 (f.z sLow)) :
    let v := velocity f w y p
    let b := TrialFlow.trial d f w
    |2*b.deviation x*b.response p y - b.Ni^2*pairing f w v (probe b.z x)| ≤
      b.Ni^2 * (dualRate f w v * √(diag b.z x)) := by
  have hh := rank_actual hn hf hw hr hp hy (probe (f.z sLow) x)
  dsimp only at hh
  rw [read_probe (regularity hr) (hf.level low_band) (field_end hf _) hx,
    field_eq _ _ (shorter (hf.level low_band) hx)] at hh
  exact hh

theorem rank_step (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hp : 0 < p) (hy : y ∈ levels) (ha : a ∈ Icc 0 (f.z sLow)) (hb : b ∈ Icc 0 (f.z sLow)) :
    let v := velocity f w y p
    let q := TrialFlow.trial d f w
    |2*(q.h a-q.h b)*q.response p y - q.Ni^2*pairing f w v (stepTest q.z a b)| ≤
      q.Ni^2 * (dualRate f w v * √(separation q.z a b)) := by
  have hh := rank_actual hn hf hw hr hp hy (stepTest (f.z sLow) a b)
  dsimp only at hh
  have hz := hf.level low_band
  rw [read_step (regularity hr) hz (field_end hf _) ha hb,
    field_eq _ _ (shorter hz ha),field_eq _ _ (shorter hz hb),dev,dev,sub_sub_sub_cancel_right] at hh
  exact hh

end TraceCost

end PeriodicFronts
