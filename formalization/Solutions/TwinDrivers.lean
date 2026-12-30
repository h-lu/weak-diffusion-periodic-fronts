module
public import Solutions.TwinActive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An improved common bound for the physical drivers from the primitives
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

theorem drivers_of_shift {P Q : Leg d} (hp : Frame k K ε η P) (hq : Frame k K ε η Q)
    (hi : Side i) (he : 0 < ε)
    (hh : 14*|B (Q.z u)-B (P.z t)| + 2*ε*|inverseSlope Q.Q u (Q.z u) -
      inverseSlope P.Q t (P.z t)| ≤ levelC k K*M) :
    Drivers (k/2) (levelC k K) M (arc i P) (arc i Q) t u := by
  have hz := (hq.read u).data
  refine ⟨7*B (Q.z u),⟨by linarith only [hz.pos,hz.cut],by
    linarith only [B_le_one (Q.z u)]⟩,?_⟩
  let x := (arc i P).x t + 3*i/50
  let y := B (Q.z u)-B (P.z t)
  let p := inverseSlope Q.Q u (Q.z u)-inverseSlope P.Q t (P.z t)
  have hx : |-7*y*x| ≤ 14*|y| := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 7)]
    have hh' : |x| ≤ 2 := hp.line hi t
    linarith only [mul_le_mul_of_nonneg_left hh' (abs_nonneg y)]
  have hu : |2*ε*i*p| = 2*ε*|p| := by
    rw [abs_mul,abs_mul,hi.abs_eq,mul_one,abs_of_pos (show 0 < 2*ε by positivity)]
  refine le_trans (b := |-7*y*x+2*ε*i*p|) ?_ (((abs_add_le _ _).trans
    (add_le_add hx hu.le)).trans (hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (levelC_pos hz.pos hz.M_pos).le)))
  rw [hp.velocity hi,hq.velocity hi]
  unfold x y p
  exact le_of_eq (congrArg abs (by ring))

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem pressure_gap (t : ℝ) :
    |inverseSlope H.Q.Q (H.f t) (H.Q.z (H.f t))-inverseSlope H.P.Q t (H.P.z t)| ≤
      3*viewC k K*H.amp :=
  (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (h₀.compare t)

theorem improved (ha : 0 < H.amp) (hh : H.Quiet k M) (he : ε ≤ M)
    (hs : 4*smallC k K*(root η)^2 ≤ M) : H.Control k K η (extraC k K*M*H.amp) := by
  have hm := h₀.visc.trans_le he
  have hc := levelC_pos h₀.pos h₀.big
  have hv := viewC_pos h₀.pos h₀.big
  have hu := extraC_pos h₀.pos h₀.big
  intro n
  refine Comparison.estimate ⟨h₀.pair n,hc,by positivity,?_⟩ h₀.cond
  intro t _
  refine drivers_of_shift (h₀.frame₁ n) (h₀.frame₂ n) (h₀.orient n) h₀.visc ?_
  have hB := (h₀.nB_le t).trans (mul_le_mul_of_nonneg_left
    (h₀.crossing_estimate ha hh hs t) (by norm_num : (0:ℝ) ≤ 2))
  rw [nB,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hB
  let p := |inverseSlope H.Q.Q (H.f t) (H.Q.z (H.f t))-inverseSlope H.P.Q t (H.P.z t)|
  have hp : ε*p ≤ M*(3*viewC k K*H.amp) :=
    mul_le_mul he (h₀.pressure_gap t) (abs_nonneg _) hm.le
  change 14*|B (H.Q.z (H.f t))-B (H.P.z t)|+2*ε*p ≤ _
  rw [← mul_assoc,← mul_assoc,extraC,mul_div_cancel₀ _ hc.ne']
  linarith only [hB,hp]

theorem quiet_demand (ha : 0 < H.amp) (hh : H.Quiet k M) (he : ε ≤ M)
    (hs : 4*smallC k K*(root η)^2 ≤ M) : H.Bounded (localC k K*M*H.amp) := by
  have hu := h₀.improved ha hh he hs
  intro t
  have hr := h₀.shift_estimate ha hh hs t
  rw [nr,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hr
  unfold demand localC
  linarith only [hr,h₀.lam_bound hu t]

end Good

end Coupling

end Twin

end PeriodicFronts
