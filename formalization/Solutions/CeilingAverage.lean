module
public import Solutions.CeilingMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Averaging the strict contact inequality at the moving clock
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Readout d k M f) (hw : Speed w)
include h

theorem reciprocal_cont (hx : x ∈ openLevels) (n : ℕ) :
    ContinuousOn (fun s => 1 / f.vel s x ^ n) band :=
  continuousOn_const.div ((vel_band h.valid x).pow n)
    (fun _ hs => (pow_pos (Moving.pos h.valid h.regular hs hx) n).ne')

theorem jet_cont (hx : x ∈ openLevels) : ContinuousOn (jet f x) band :=
  (continuousOn_const.mul (reciprocal_cont h hx 2)).sub
    (continuousOn_const.mul (reciprocal_cont h hx 3))

include hw

theorem jet_mean (hx : x ∈ openLevels) :
    total f w (jet f x) / f.travel w = diffusion f w x := by
  let J := fun (n : ℕ) s => w s * f.j s * (1 / f.vel s x ^ n)
  have hi (n : ℕ) : IntegrableOn (J n) band := total_int h.valid hw (reciprocal_cont h hx n)
  have he (s : ℝ) : w s * f.j s * jet f x s =
      deriv (deriv f.u) x * J 2 s - (2*(deriv f.u x)^2) * J 3 s := by
    unfold jet J
    ring
  unfold total
  simp_rw [he]
  rw [integral_sub ((hi 2).const_mul _) ((hi 3).const_mul _),
    integral_const_mul,integral_const_mul]
  unfold J diffusion Moving.moment total
  ring

theorem decline (hl : l ∈ levels) (hx : x ∈ Icc (-l) l)
    (hh : 0 < parabola l x) (hp : 4*cap d/3 < p)
    (hc : p ≤ height l (cap d) f x) (hm : IsLocalMax (height l (cap d) f) x) :
    diffusion f w x - 2*f.mean w 0 ≤ -loss (cap d) p M := by
  have hi : x ∈ openLevels := abs_lt.mp ((abs_le.mpr hx).trans_lt hl.2)
  let F := fun s => f.P s 0
  let U := loss (cap d) p M
  have hF := h.valid.P_cont zero_level
  have hv : ContinuousOn (fun s => 2 * F s + -U) band :=
    (continuousOn_const.mul hF).add continuousOn_const
  have he := total_le h.valid hw (jet_cont h hi) hv
    (fun _ hs => margin h hl hx hh hp hc hm hs)
  rw [total_shift h.valid hw hF] at he
  have ht := h.valid.travel_pos hw
  rw [← jet_mean h hw hi]
  change total f w (jet f x) / f.travel w - 2 * (total f w F / f.travel w) ≤ -U
  rw [← mul_div_assoc,← sub_div,div_le_iff₀ ht]
  linarith only [he]

end Ceiling

end PeriodicFronts
