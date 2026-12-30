module
public import Solutions.ProbeMotion
public import Solutions.EdgePhysical
public import Solutions.PathClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The full-period displacement in the edge norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

def advance (ε ν T : ℝ) := ε*ν^2*T/2

theorem advance_pos (hε : 0 < ε) (hν : 0 < ν) (ht : 0 < T) : 0 < advance ε ν T := by
  unfold advance
  positivity

theorem translated_field (hc : ClassicalOn ε η univ Φ) (s : ℝ) :
    Continuous (electric (translates Φ s)) :=
  hc.field_cont.comp (continuous_const.add continuous_id')

theorem translated_average (hp : Function.Periodic Φ T) (s : ℝ) :
    (∫ t in (0:ℝ)..T, F (electric (translates Φ s) t)) = ∫ t in (0:ℝ)..T, F (electric Φ t) := by
  have h : Function.Periodic (fun t => F (electric Φ t)) T := by
    intro t
    simp only [electric,hp t]
  change (∫ t in (0:ℝ)..T, F (electric Φ (s+t))) = _
  rw [intervalIntegral.integral_comp_add_left (fun t => F (electric Φ t)),add_zero,
    h.intervalIntegral_add_eq s 0,zero_add]

theorem motion_full (hc : ClassicalOn ε η univ Φ) (hp : Function.Periodic Φ T)
    (hε : 0 < ε) (ht : 0 < T) (hν : ν = edgeRate ε Φ T) (s r : ℝ) :
    motion ε ν (electric (translates Φ s)) T r 0 = r + advance ε ν T := by
  have hi := edgeRate_identity hε ht Φ
  rw [← hν] at hi
  have hh : Continuous (fun t => F (electric (translates Φ s) t)) :=
    continuous_const.mul (translated_field hc s)
  unfold motion speed slopeSpeed advance
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_add intervalIntegrable_const
    ((hh.intervalIntegrable _ _).const_mul ν),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,translated_average hp s]
  linarith only [congrArg (fun z => ν*z) hi]

end Attract

end PeriodicFronts
