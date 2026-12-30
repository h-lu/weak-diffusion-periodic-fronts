module
public import Solutions.MixConvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pointwise inequality with the two given derivatives of the diffusivity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

variable (F : Flow α k K l r)

def speed (e t x : ℝ) := sign e (F.g t x)*F.rate t x
def smoothed (e t : ℝ) := flux (F.a t) (H e (F.g t))

theorem speed_time (he : 0 < e) (ht : t ∈ F.regular) (hx : x ∈ openLevels) :
    HasDerivAt (fun u => H e (F.g u) x) (speed F e t x) t :=
  soft_deriv he (F.g_time ht hx)

theorem speed_cont (he : 0 < e) :
    ContinuousOn (Function.uncurry (speed F e)) (F.regular ×ˢ openLevels) :=
  ((sign_cont he).comp_continuousOn (F.smooth F.g (by simp)).continuousOn).mul F.rate_cont

theorem smooth_flux (he : 0 < e) (ht : t ∈ F.regular) : Smooth (smoothed F e t) :=
  (((B_smooth.pow 2).mul (F.coeff ht).smooth)).mul (H_smooth he (F.g_smooth ht))

theorem flux_zero (he : 0 < e) (ht : t ∈ F.regular) :
    deriv (smoothed F e t) 0 = 0 := by
  apply even_deriv (smooth_flux F he ht)
  intro y hy
  obtain ⟨hg,ha,_⟩ := (F.data _ (F.incl ht)).2.2.2.2.2.2.1 _ hy
  simp only [smoothed,flux,H,B,neg_sq,hg,ha]

theorem flux_nonneg (he : 0 < e) (ht : t ∈ F.regular) (hx : x ∈ levels) :
    0 ≤ smoothed F e t x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (F.pos.le.trans ((F.coeff ht).lower _ (levels_open hx))))
    (soft_pos he _).le

theorem speed_le (he : 0 < e) (ht : t ∈ F.regular) (hx : x ∈ levels) :
    speed F e t x ≤ deriv (deriv (smoothed F e t)) x +
      (19*K*e + 2*|F.V t 0|) + |F.j t x| := by
  have hi := levels_open hx
  have hf := F.coeff ht
  have hd : Smooth (diffusion F.a t) := (B_smooth.pow 2).mul hf.smooth
  have hh : 0 ≤ diffusion F.a t x := mul_nonneg (sq_nonneg _)
    (F.pos.le.trans (hf.lower _ hi))
  have hu : sign e (F.g t x)*deriv (deriv (F.V t)) x ≤
      deriv (deriv (smoothed F e t)) x + (19*K)*e :=
    diffusion_le he (F.g_smooth ht) hd hi hh (hf.second_le F.pos hi)
  have hv (u : ℝ) : sign e (F.g t x)*u ≤ |u| :=
    (le_abs_self _).trans (abs_unit_mul (sign_le he _) le_rfl)
  rw [speed,F.rate_eq ht hx]
  linarith only [hu,hv (F.V t 0),hv (F.j t x)]

end Kato

end Mix

end PeriodicFronts
