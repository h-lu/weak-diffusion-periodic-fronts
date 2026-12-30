module
public import Solutions.TwinVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds for the physical sensor speed difference and the matched derivative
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

def velocityC (k K : ℝ) := 16*(3*viewC k K)+7*fieldC k K
def derivC (k K : ℝ) := velocityC k K + demandC k K*20

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem gapP_bound (ha : 0 < H.amp) (t : ℝ) : |H.gapP t| ≤ 3*viewC k K := by
  rw [gapP,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact h₀.pressure_gap t

theorem nB_bound (ha : 0 < H.amp) (t : ℝ) : |H.nB t| ≤ 3*viewC k K := by
  rw [nB,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h₀.compare t))

theorem vel₁_eq (t : ℝ) :
    H.vel₁ t = B (H.P.z t)*F (electric H.P.Y t)+2*ε*inverseSlope H.P.Q t (H.P.z t) :=
  ((h₀.frame₁ 0).sensor_deriv t).deriv

theorem vel₂_eq (t : ℝ) :
    H.vel₂ t = B (H.Q.z (H.f t))*F (electric H.Q.Y (H.f t))+
      2*ε*inverseSlope H.Q.Q (H.f t) (H.Q.z (H.f t)) :=
  ((h₀.frame₂ 0).sensor_deriv _).deriv

theorem nV_eq (t : ℝ) : H.nV t = H.nB t*F (electric H.P.Y t)+
    B (H.Q.z (H.f t))*(7*H.nE t) + H.gapP t*(2*ε) := by
  rw [nV,h₀.vel₂_eq,h₀.vel₁_eq]
  unfold nB nE dE gapP F
  ring

theorem nV_bound (ha : 0 < H.amp) (t : ℝ) : |H.nV t| ≤ velocityC k K := by
  have he : |F (electric H.P.Y t)| ≤ 14 := by
    rw [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    have hb : |electric H.P.Y t| ≤ 2 := (h₀.frame₁ 0).electric_bound t
    linarith only [hb]
  have hh := mul_le_mul (h₀.nB_bound ha t) he (abs_nonneg _)
    ((abs_nonneg _).trans (h₀.nB_bound ha t))
  have h₁ : |7*H.nE t| ≤ 7*fieldC k K := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    exact mul_le_mul_of_nonneg_left (h₀.field_bound ha t) (by norm_num)
  have h₂ := Mix.abs_unit_mul
    (Mix.abs_B (levels_open (h₀.read₂ (H.f t)).data.level)) h₁
  have h₃ : |2*ε| ≤ 2 := by
    rw [abs_of_pos (mul_pos (by norm_num) h₀.visc)]
    linarith only [h₀.left.2.2.1]
  have h₄ := mul_le_mul (h₀.gapP_bound ha t) h₃ (abs_nonneg _)
    ((abs_nonneg _).trans (h₀.gapP_bound ha t))
  rw [h₀.nV_eq,velocityC]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul (H.nB t),abs_mul (H.gapP t)]
  linarith only [hh,h₂,h₄]

theorem nD_bound (ha : 0 < H.amp) (t : ℝ) : |H.nD t| ≤ derivC k K := by
  apply (abs_add_le _ _).trans
  apply add_le_add (h₀.nV_bound ha t)
  rw [abs_mul]
  exact mul_le_mul (h₀.nl_bound ha t) (h₀.vel₂_bound t) (abs_nonneg _)
    (demandC_pos h₀.pos h₀.big).le

theorem nD_int (ha : 0 < H.amp) (l r : ℝ) : IntegrableOn H.nD (Icc l r) :=
  h₀.integrable _ _ (fun _ ht => h₀.nD_cont ht) (fun _ _ => h₀.nD_bound ha _)

end Good

end Coupling

end Twin

end PeriodicFronts
