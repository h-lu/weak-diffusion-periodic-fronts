module
public import Solutions.PassOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Upper and positive lower speed bounds on the incoming arc
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

namespace Frame
variable (a : Frame k K ε η P) (hi : Side i) (he : 0 < ε) (hs : ε ≤ k^2/4)
include a hi he hs

theorem correction (t : ℝ) : |2*ε*i*inverseSlope P.Q t (P.z t)| ≤ k/2 := by
  have hk := (a.read t).data.pos
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2*ε by positivity),hi.abs_eq,mul_one,
    abs_of_nonneg (a.inv_bound t).1]
  apply (mul_le_mul_of_nonneg_left (a.inv_bound t).2 (by positivity : 0 ≤ 2*ε)).trans
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hk]
  linarith only [hs]

theorem v_bound (t : ℝ) : |(arc i P).v t| ≤ 20 := by
  have hz := (a.read t).data
  have hB := B_le_one (P.z t)
  rw [a.velocity hi]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (B_pos (levels_open hz.level)),abs_of_pos
    (by norm_num : (0:ℝ)<7)]
  have hu := mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 7) hB)
    (a.line hi t) (abs_nonneg _) (by norm_num)
  linarith only [hu,a.correction hi he hs t,hz.cut,hB]

theorem v_lower (t : ℝ) (hx : (arc i P).x t ≤ bridge) : k/2 ≤ (arc i P).v t := by
  have hz := (a.read t).data
  have hh : 1 ≤ -7*((arc i P).x t+3*i/50) := by
    unfold bridge at hx
    linarith only [hx,(le_abs_self i).trans_eq hi.abs_eq]
  have hp := mul_le_mul hh hz.cut hz.pos.le (by linarith only [hh])
  rw [a.velocity hi]
  linarith only [hp,(abs_le.mp (a.correction hi he hs t)).1]

theorem run (hη : 0 < η) (hc : Crossing (arc i P)) : Run (k/2) η (arc i P) := by
  have hz := (a.read 0).data
  have hk := hz.cut.trans (B_le_one _)
  exact ⟨hc,half_pos hz.pos,by linarith only [hk],hη,a.dx hi,a.dz i,a.x_bound hi,
    a.z_bound hi,a.v_bound hi he hs,a.v_lower hi he hs⟩

end Frame

/-- The first leg is evaluated at t and the second at u. The term with L
has a sign and is retained until the end of the landing estimate. -/
def Drivers (m C M : ℝ) (U T : Arc) (t u : ℝ) :=
  ∃ L ∈ Icc m (7:ℝ), |T.v u-U.v t+L*(T.x u-U.x t)| ≤ C*(|T.z u-U.z t|+M)

theorem Drivers.flip {U T : Arc} (h : Drivers m C M U T t u) : Drivers m C M T U u t := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨L,hL,?_⟩
  rw [show U.v t - T.v u + L * (U.x t - T.x u) =
    -(T.v u-U.v t+L*(T.x u-U.x t)) by ring,abs_neg,abs_sub_comm (U.z t)]
  exact he

end Passage

end PeriodicFronts
