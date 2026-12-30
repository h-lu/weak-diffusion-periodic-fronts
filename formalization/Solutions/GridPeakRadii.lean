module
public import Solutions.GridReachCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global radii at a putative positive peak
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}

theorem cap_short (hn : Near d) : capLength d ≤ 99/100 := by
  have he := Observation.gap_ratio hn
  have hc := (cap_spec hn).1
  by_contra! h
  have hi := mul_le_mul hn.2
    (pow_le_pow_left₀ (by linarith only [hc.2] : 0 ≤ 2-capLength d)
      (by linarith only [h] : 2-capLength d ≤ 101/100) 2)
    (sq_nonneg _) (by norm_num)
  have hj := mul_le_mul Observation.ratio_bounds.1.le (pow_le_pow_left₀ (by norm_num) h.le 2)
    (by norm_num) (by linarith only [Observation.ratio_bounds.1])
  linarith only [hi,hj,he]

theorem peak_radii (hp : Recur.Peak d w G) :
    Hit ⟨point 1,point 99000⟩ (capLength d) ∧
    Hit ⟨point 1,point 90000⟩ (1-(G 0).z sLow) := by
  have hr := length_lower hp
  have hh := ShortCrossing.crossing hp
  have hc := cap_exterior hp.near (hp.occurs.1 0)
  have he := cap_short hp.near
  change (val (point 1) ≤ capLength d ∧ capLength d ≤ val (point 99000)) ∧
    val (point 1) ≤ 1-(G 0).z sLow ∧ 1-(G 0).z sLow ≤ val (point 90000)
  norm_num [single]
  exact ⟨⟨by linarith only [hr,hc],by linarith only [he]⟩,
    by linarith only [hr],by linarith only [hh]⟩

theorem peak_gap (hp : Recur.Peak d w G) :
    gap d ≤ (253/100+9/10*gap d)*(1-(G 0).z sLow) := by
  have hf := hp.occurs.1 0
  have hz := hf.level low_band
  have hi := ShortCrossing.average_limit hp.near hp.speed hp.occurs 0
    (left_mem_Ico.mpr hz.2)
  rw [JointMass.average,div_le_iff₀ (sub_pos.mpr hz.2),ShortCrossing.limit] at hi
  linarith only [hi,JointMass.tail_crossing hf,mul_nonneg (JointMass.tariff_pos hf).le
    (sq_nonneg (1-(G 0).z sLow))]

end Grid

end PeriodicFronts
