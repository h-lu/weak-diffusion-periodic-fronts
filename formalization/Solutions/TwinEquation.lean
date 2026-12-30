module
public import Solutions.TwinSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact pressure balance for the matched difference in diffusion time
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

def flowFlux (H : Coupling d) (t y : ℝ) := H.mobility t y*H.diff t y
def combined (H : Coupling d) (t y : ℝ) :=
  inverseSlope H.P.Q t y - (1+H.lam t)*inverseSlope H.Q.Q (H.f t) y

theorem slope_pos {U : Positions} (hv : View d k K (centered U t) s (shift U t) z)
    (hx : x ∈ openLevels) : 0 < Plan.slope U t x :=
  pos_of_mul_pos_right (hv.data.pos.trans_le (slope_mem hv hx).1) (B_pos hx).le

theorem inv_smooth {U : Positions} (hv : View d k K (centered U t) s (shift U t) z) :
    Mix.Smooth (inverseSlope U t) :=
  contDiffOn_const.div (slope_smooth hv) fun _ hx => (slope_pos hv hx).ne'

theorem slope_balance {P : Series d} (hp : P.Legal W ε η) (t : ℝ) (hx : x ∈ levels) :
    HasDerivAt (fun s => centered P.Q s x) (-ε*restore (inverseSlope P.Q t) x) t := by
  have hh := (hp.inv.2.2 t).2.2.2.2.2.2.2.2.2 x hx
  exact hh.2.2.2.congr_deriv (by unfold restore; ring)

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem split (t : ℝ) :
    EqOn (H.combined t) (fun x => H.flowFlux t x+H.forcing t x) openLevels := by
  intro x hx
  have hp := (slope_pos (h₀.read₁ t) hx).ne'
  have hq := (slope_pos (h₀.read₂ (H.f t)) hx).ne'
  change H.combined t x = H.flowFlux t x + H.forcing t x
  rw [combined,flowFlux,forcing,H.D_eq _ hx,H.pressure_eq _ hx,diff,dr,centered,centered,
    inverseSlope,inverseSlope]
  field_simp
  ring

theorem combined_restore (t : ℝ) (hx : x ∈ openLevels) :
    restore (H.combined t) x =
      restore (inverseSlope H.P.Q t) x - (1+H.lam t)*restore (inverseSlope H.Q.Q (H.f t)) x := by
  unfold combined
  rw [restore_sub (inv_smooth (h₀.read₁ t))
      (contDiffOn_const.mul (inv_smooth (h₀.read₂ (H.f t)))) hx,
    restore_scale (inv_smooth (h₀.read₂ (H.f t))) hx]

theorem diff_smooth (t : ℝ) : Mix.Smooth (H.diff t) :=
  (h₀.read₂ (H.f t)).reg.smooth.sub (h₀.read₁ t).reg.smooth

theorem flow_smooth (ht : H.Tame K L) (t : ℝ) : Mix.Smooth (H.flowFlux t) :=
  ((Mix.B_smooth.pow 2).mul (ht t).1.smooth).mul (h₀.diff_smooth t)

theorem diff_time (ht : H.regular t) (hx : x ∈ levels) :
    HasDerivAt (fun s => H.diff s x) (ε*restore (H.combined t) x) t := by
  have hu := (slope_balance h₀.snd (H.f t) hx).comp t (h₀.rate_pos ht).1.hasDerivAt
  refine (hu.fun_sub (slope_balance h₀.fst t hx)).congr_deriv ?_
  rw [h₀.combined_restore t (levels_open hx),lam_eq ht,rate]
  ring

theorem equation (hc : H.Tame K L) (hl : 0 < L) (ht : H.regular (t/ε)) (hx : x ∈ levels) :
    HasDerivAt (fun s => H.diff (s/ε) x)
      (deriv (deriv (H.flowFlux (t/ε))) x + 2*H.flowFlux (t/ε) 0 + H.source (t/ε) x) t := by
  have he := ((h₀.diff_time ht hx).comp t ((hasDerivAt_id' t).div_const ε))
  refine he.congr_deriv ?_
  rw [restore_congr (h₀.split _) (levels_open hx),
    restore_add (h₀.flow_smooth hc _) (h₀.flux hc hl _).smooth (levels_open hx)]
  have hp := h₀.visc
  rw [show ∀ a : ℝ, ε*a*(1/ε) = a by intro a; field_simp]
  rfl

end Good

end Coupling

end Twin

end PeriodicFronts
