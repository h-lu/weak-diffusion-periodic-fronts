module
public import Solutions.PowerHardyPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A potential with an exponential extension across zero
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def potential (m a b x : ℝ) :=
  if x ≤ 0 then m^2 * exp (2*x/m) else m^2+2*m*x+a*x^2+b*x^3

def tangent (m a b x : ℝ) :=
  if x ≤ 0 then m * exp (2*x/m) else m+a*x+3*b*x^2/2

theorem right_value (hx : 0 ≤ x) :
    potential m a b x = m^2+2*m*x+a*x^2+b*x^3 := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx,potential]
  simp [potential,not_le.mpr hx]

theorem right_tangent (hx : 0 ≤ x) :
    tangent m a b x = m+a*x+3*b*x^2/2 := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx,tangent]
  simp [tangent,not_le.mpr hx]

theorem tangent_cont (m a b : ℝ) : Continuous (tangent m a b) := by
  unfold tangent
  exact Continuous.if_le
    (continuous_const.mul (((continuous_const.mul continuous_id').div_const _).rexp))
    ((continuous_const.add (continuous_const.mul continuous_id')).add
      ((continuous_const.mul (continuous_id'.pow 2)).div_const _))
    continuous_id' continuous_const (by intro x hx; simp [hx])

theorem potential_rate (m a b x : ℝ) :
    HasDerivAt (potential m a b) (2*tangent m a b x) x := by
  have hl (hx : x ≤ 0) :
      HasDerivWithinAt (potential m a b) (2*tangent m a b x) (Iic 0) x := by
    have he : HasDerivAt (fun t => m^2 * exp (2*t/m)) (2*tangent m a b x) x := by
      refine (((((hasDerivAt_id' x).const_mul 2).div_const m).exp).const_mul (m^2)).congr_deriv ?_
      simp only [tangent,if_pos hx]
      by_cases hm : m = 0
      · simp [hm]
      field_simp
    exact he.hasDerivWithinAt.congr (fun t ht => if_pos ht) (if_pos hx)
  have hr (hx : 0 ≤ x) :
      HasDerivWithinAt (potential m a b) (2*tangent m a b x) (Ici 0) x := by
    have he : HasDerivAt (fun t => m^2+2*m*t+a*t^2+b*t^3) (2*tangent m a b x) x := by
      have h := hasDerivAt_id' x
      refine ((((hasDerivAt_const x (m^2)).add (h.const_mul (2*m))).add
        ((h.fun_pow 2).const_mul a)).add ((h.fun_pow 3).const_mul b)).congr_deriv ?_
      rw [right_tangent hx]
      ring
    exact he.hasDerivWithinAt.congr (fun t ht => right_value ht) (right_value hx)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (hl hx.le).hasDerivAt (Iic_mem_nhds hx)
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    exact (hl hx.le).union (hr hx.ge)
  exact (hr hx.le).hasDerivAt (Ici_mem_nhds hx)

end PowerHardy

end PeriodicFronts
