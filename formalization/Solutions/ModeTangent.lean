module
public import Solutions.ModeNeutral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The time tangent solves the same primitive and field system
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


theorem tangent_sensor (hn : FullProfile ε Φ n) (hc : RegularPeriodic ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (sensor Φ)
      ((tangent ε (electric Φ) (quantile d n)).G t (crossLevel d n t)) t :=
  hn.sensor_rate hc.1 hε hη t

theorem tangent_voltage (hn : FullProfile ε Φ n) (hc : RegularPeriodic ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (deriv (electric Φ))
      (beta/η * (deriv PeriodicFronts.R (electric Φ t) * deriv (electric Φ) t -
        (tangent ε (electric Φ) (quantile d n)).G t (crossLevel d n t))) t := by
  have he := (hc.1.2.2.1 t (mem_univ _)).differentiableAt.hasDerivAt
  have hr := (R_deriv (electric Φ t)).differentiableAt.hasDerivAt.comp t he
  refine ((((hr.fun_sub (tangent_sensor hn hc hε hη t)).const_mul beta).div_const η
    ).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun u => (hc.1.2.2.1 u (mem_univ _)).deriv

theorem tangent_regular (hn : FullProfile ε Φ n) (hc : RegularPeriodic ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) :
    (tangent ε (electric Φ) (quantile d n)).Regular := by
  have he := hc.1.electric_smooth hε hη
  refine ⟨(contDiff_infty_iff_deriv.mp he).2,fun t {y} hy => ?_⟩
  have hb : ContDiff ℝ ∞ (fun z : ℝ × ℝ => B z.2) :=
    contDiff_const.sub (contDiff_snd.pow 2)
  have hf : ContDiff ℝ ∞ (fun z : ℝ × ℝ => F (electric Φ z.1)) :=
    contDiff_const.mul (he.comp contDiff_fst)
  exact (hb.mul hf).contDiffAt.add (contDiffAt_const.mul (hn.pressure_joint t hy))

theorem tangent_equation (hn : FullProfile ε Φ n) (hc : RegularPeriodic ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (s : ℝ) :
    (tangent ε (electric Φ) (quantile d n)).Equation ε η s
      (electric Φ) (quantile d n) (crossLevel d n) := by
  refine ⟨tangent_regular hn hc hε hη,fun t {y} hy => tangent_primitive hn hc t hy,
    fun {_} _ => tangent_voltage hn hc hε hη _,?_⟩
  intro t _ y hy
  have hh : -y ∈ openLevels := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  rw [← tangent_point hn t hh,← tangent_point hn _ hy,pointAt,hn.quantile_odd _ hy,
    ← sub_eq_add_neg,tangent_symm hn]
  rfl


end PastFlow

end Attract

end PeriodicFronts
