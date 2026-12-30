module
public import Solutions.TwinSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical derivative of the normalized potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem potential_derivative {P : Series d} (hp : P.Legal W ε η) (he : 0 < ε) (hη : 0 < η)
    (t : ℝ) (hx : x ∈ levels) :
    HasDerivAt (fun s => shapePotential (centered P.Q s) x)
      (2*ε*(recSlope (Plan.slope P.Q t) x-recSlope (Plan.slope P.Q t) 0)) t := by
  obtain ⟨n,hn⟩ := hp.alt.2.1.fullProfile he hη
  have hh (y : ℝ) (hy : y ∈ levels) : pressureRatio (P.Y t) y = recSlope (Plan.slope P.Q t) y := by
    rw [pressureRatio,stateP_eq _ (levels_open hy),recSlope,hp.inv.derivative hn _ (levels_open hy),
      one_div,div_eq_mul_inv,mul_inv_rev]
  have hd := hp.inv.potential_time hn hp.alt.2.1.1 he hη t hx
  rw [hh _ hx,hh _ zero_level] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (hp.inv.potential_formula hn _ hx).symm)

def push (H : Coupling d) (t x : ℝ) := 2*(-H.coef t x*(B x*H.mode t x+B x*H.nr t)+
  H.nl t*H.press t x)

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem push_eq (ha : 0 < H.amp) (t : ℝ) (hx : x ∈ levels) :
    H.push t x = 2*((1+H.lam t)*H.press t x-recSlope (Plan.slope H.P.Q t) x)/H.amp := by
  have hp := (slope_pos (h₀.read₁ t) (levels_open hx)).ne'
  have hq := (slope_pos (h₀.read₂ (H.f t)) (levels_open hx)).ne'
  have hb := (B_pos (levels_open hx)).ne'
  unfold push coef product press mode diff centered nr dr nl recSlope
  field_simp
  ring

theorem height_cont (hx : x ∈ levels) : Continuous (fun t => H.height t x) := by
  simp_rw [fun t => h₀.height_sub t hx]
  have hp := fun t => potential_derivative h₀.fst h₀.visc h₀.relax t hx
  have hq := fun t => potential_derivative h₀.snd h₀.visc h₀.relax t hx
  exact (((continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)).comp
    h₀.continuous).sub (continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt)).div_const _

theorem height_time (ha : 0 < H.amp) (ht : H.regular t) (hx : x ∈ levels) :
    HasDerivAt (fun s => H.height s x) (ε*(H.push t x-H.push t 0)) t := by
  have hp := potential_derivative h₀.fst h₀.visc h₀.relax t hx
  have hq := (potential_derivative h₀.snd h₀.visc h₀.relax (H.f t) hx).comp t
    (h₀.rate_pos ht).1.hasDerivAt
  simp_rw [fun s => h₀.height_sub s hx]
  refine ((hq.fun_sub hp).div_const _).congr_deriv ?_
  rw [h₀.push_eq ha t hx,h₀.push_eq ha t zero_level,lam_eq ht,rate,press]
  ring

theorem push_cont (ht : H.regular t) (hx : x ∈ openLevels) :
    ContinuousAt (Function.uncurry H.push) (t,x) := by
  have hb := (joint_weight (t,x)).continuousAt
  have hu := h₀.dr_cont.continuousAt.comp (x := (t,x)) continuousAt_fst
  have hv := (h₀.lam_smooth ht).continuousAt.comp (x := (t,x)) continuousAt_fst
  exact continuousAt_const.mul (((h₀.coef_joint _ ht x hx).continuousAt.neg.mul
    ((hb.mul ((h₀.diff_cont t hx).div_const _)).add (hb.mul (hu.div_const _)))).add
      ((hv.div_const _).mul (h₀.press_joint _ ht x hx).continuousAt))

end Good

end Coupling

end Twin

end PeriodicFronts
