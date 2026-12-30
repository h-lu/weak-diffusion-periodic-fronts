module
public import Solutions.TwinEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global matched errors for any valid bound on the driving terms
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

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem late (hc : H.Control k K η M) (ht : t ∈ Icc (H.a n) (H.P.hit (n+1))) :
    |H.ds t| ≤ 2*smallC k K*(root η)^2*M := by
  rw [← h₀.sensor_gap n]
  refine ((hc n).z_after ht).trans ?_
  change smallC k K*(root η)^2*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h₀.cost hc n)
    (mul_nonneg h₀.small_pos.le (sq_nonneg (root η)))]

theorem obs (hc : H.Control k K η M) (t : ℝ) :
    |H.ds t| ≤ 4*smallC k K*(root η)^2*M := by
  obtain ⟨n,ht⟩ := h₀.fst.contains t
  rcases le_total t (H.a n) with hl|hl
  · have ha : H.a n ≤ H.P.hit (n+1) := (hc n).fst.time.2.le
    have hh := h₀.late hc (n := n) (left_mem_Icc.mpr ha)
    rw [← h₀.sensor_gap n,gapZ,(hc n).join] at hh
    rw [← h₀.sensor_gap n]
    apply ((hc n).z_early ⟨ht.1,hl⟩).trans
    rw [h₀.entry_eq,exitErr]
    linarith only [hh,(h₀.entries hc n).1]
  have hh := h₀.late hc (n := n) (t := t) ⟨hl,ht.2.le⟩
  linarith only [hh,abs_nonneg (H.ds t)]

theorem obs_coarse (hc : H.Control k K η M) (t : ℝ) : |H.ds t| ≤ 2*M := by
  linarith only [h₀.obs hc t,mul_le_mul_of_nonneg_right h₀.shrink (hc 0).error_nn]

theorem elec (hc : H.Control k K η M) (t : ℝ) :
    |H.dE t| ≤ 4*sizeX (k/2) (levelC k K)*M := by
  obtain ⟨n,ht⟩ := h₀.fst.contains t
  have hp := sizeX_pos (hc n).fst.pos (hc n).const_pos
  rw [← h₀.field_gap n]
  rcases le_total t (H.a n) with hl|hl
  · apply ((hc n).x_le ⟨ht.1,hl⟩).trans
    linarith only [mul_le_mul_of_nonneg_left (h₀.cost hc n) hp.le]
  rw [gapX,(hc n).field t ⟨hl,ht.2.le⟩,sub_self,abs_zero]
  exact mul_nonneg (by positivity) (hc n).error_nn

theorem speed (hc : H.Control k K η M) (ht : H.regular t) :
    |H.rate t| ≤ 2*timeC (k/2) (levelC k K)*M := by
  obtain ⟨n,ht,hu⟩ := ht
  rw [rate,abs_sub_comm]
  apply ((hc n).rate_all ht hu).trans
  linarith only [mul_le_mul_of_nonneg_left (h₀.cost hc n)
    (timeC_pos (hc n).fst.pos (hc n).const_pos).le]

theorem compare (t : ℝ) :
    |H.dr t|+|B (H.Q.z (H.f t))-B (H.P.z t)|+
      |inverseSlope H.Q.Q (H.f t) (H.Q.z (H.f t))-inverseSlope H.P.Q t (H.P.z t)| ≤
      3*viewC k K*H.amp := by
  have hh := (h₀.frame₁ 0).compare (h₀.frame₂ 0) (h₀.orient 0) (h₀.leg_size 0 t)
  apply hh.trans
  change viewC k K*(|gapZ (H.left 0) (H.right 0) H.f t|+H.amp) ≤ _
  rw [h₀.sensor_gap]
  linarith only [mul_le_mul_of_nonneg_left (h₀.obs_coarse h₀.control t)
    (viewC_pos h₀.pos h₀.big).le]

theorem radius (t : ℝ) : |H.dr t| ≤ 3*viewC k K*H.amp :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h₀.compare t))

end Good

end Coupling

end Twin

end PeriodicFronts
