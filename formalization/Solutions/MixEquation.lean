module
public import Solutions.MixRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two integrated equations with the exact center term
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem recover (hc : ContinuousOn g openLevels) (hd : ∀ y ∈ levels, HasDerivAt h (g y) y)
    (hz : h 0 = 0) (hx : x ∈ levels) : anchored g x = h x := by
  change (∫ y in (0:ℝ)..x, g y) = _
  have hi : uIcc 0 x ⊆ levels := by rw [uIcc_of_le hx.1]; exact level_between zero_level hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hy => hd _ (hi hy)) (level_integral hc (levels_open hx)),hz,sub_zero]

namespace Flow
variable (F : Flow α k K l r)

def firstRate (t x : ℝ) := deriv (F.V t) x + 2*x*F.V t 0 + anchored (F.j t) x

theorem firstRate_eq (ht : t ∈ F.regular) (hx : x ∈ levels) :
    anchored (F.rate t) x = F.firstRate t x := by
  refine recover (Radial.section_cont F.rate_cont ht) ?_ ?_ hx
  · intro y hy
    rw [F.rate_eq ht hy]
    exact (((twice (F.flux_smooth ht) (levels_open hy)).fun_add
      (((hasDerivAt_id' y).const_mul 2).mul_const (F.V t 0))).fun_add
        (level_primitive_deriv (F.source ht).cont (levels_open hy))).congr_deriv (by ring)
  simp [firstRate,F.flux_neumann ht,anchored]

theorem secondRate_eq (ht : t ∈ F.regular) (hx : x ∈ levels) :
    anchored (anchored (F.rate t)) x =
      F.V t x - B x * F.V t 0 + anchored (anchored (F.j t)) x := by
  refine recover (h := fun x => F.V t x - B x * F.V t 0 + anchored (anchored (F.j t)) x)
    (primitive_cont (Radial.section_cont F.rate_cont ht)) ?_ ?_ hx
  · intro y hy
    rw [F.firstRate_eq ht hy]
    refine (((diff (F.flux_smooth ht) (levels_open hy)).fun_sub
      ((B_deriv y).mul_const (F.V t 0))).fun_add
        (level_primitive_deriv (primitive_cont (F.source ht).cont) (levels_open hy))).congr_deriv ?_
    unfold firstRate
    ring
  simp [B,anchored]

theorem primitive_time (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun s => anchored (F.g s) x) (F.firstRate t x) t := by
  rw [← F.firstRate_eq ht hx]
  exact anchored_time F.open_regular
    (F.cont.mono (prod_mono F.incl Subset.rfl)) F.rate_cont
    (fun _ hs _ hy => F.g_time hs (levels_open hy)) ht hx

theorem potential_time (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun s => shapePotential (F.g s) x)
      (-2*F.a t x*density (F.g t) x + 2*F.V t 0 + shapePotential (F.j t) x) t := by
  have hd := anchored_time (G := fun s => anchored (F.g s)) (D := fun s => anchored (F.rate s))
    F.open_regular (anchored_joint (F.cont.mono (prod_mono F.incl Subset.rfl)))
      (anchored_joint F.rate_cont) (fun s hs y hy =>
        (F.primitive_time hs hy).congr_deriv (F.firstRate_eq hs hy).symm) ht hx
  refine (hd.mul_const (-2/B x)).congr_deriv ?_
  rw [F.secondRate_eq ht hx,shapePotential,density]
  have he : F.V t x = B x^2 * F.a t x * F.g t x := rfl
  rw [he]
  have hb := B_pos (levels_open hx)
  field_simp
  ring

end Flow

end Mix

end PeriodicFronts
