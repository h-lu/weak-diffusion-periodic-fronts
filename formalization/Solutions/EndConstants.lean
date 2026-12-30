module
public import Solutions.ObservedPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Elementary scales for the open end of the displaced mass interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem scaled_upper (hn : Near d) : scaledMass d ≤ 45/100 :=
  (div_le_iff₀ Cubic.width_pos).mpr (Reset.near_size hn).2

theorem scaled_lower (hn : Near d) (hg : gap d ≤ 1/2) : 1/4 ≤ scaledMass d := by
  have hd := (Reset.near_size hn).1
  have h := (div_le_iff₀ Cubic.width_pos).mp hg
  rw [floorS,max_eq_left (neg_nonneg.mpr hd.le)] at h
  rw [scaledMass,le_div_iff₀ (show 0 < width from Cubic.width_pos),abs_of_neg hd]
  unfold Cubic.width at h
  unfold width
  linarith only [h,Stationary.band_sizes.1,band_order]

theorem cap_sq (hn : Near d) (hg : gap d ≤ 1/2) :
    capLength d ^ 2 ≤ 4*gap d := by
  have h : scaledMass d * capLength d ^ 2 = gap d * (1-capLength d) :=
    (cap_spec hn).2
  linarith only [h,mul_pos hn.1 (cap_spec hn).1.1,
    mul_le_mul_of_nonneg_right (scaled_lower hn hg) (sq_nonneg (capLength d))]

theorem ceiling_le (hn : Near d) : Ceiling.scaled d ≤ 5 := by
  change 4/3 * (gap d + 1 + 2 * scaledMass d) ≤ 5
  linarith only [hn.2,scaled_upper hn]

theorem reach_le (hn : Near d) (hf : f.Valid d) : Sweep.reach f ≤ 4 := by
  obtain ⟨_,_,hr,_⟩ := hf.frozen_at low_band
  have hp : 0 ≤ f.r sLow := by
    rw [hr]
    exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ico
      (fun _ hx => hf.position_nonneg low_band hx))
  have hm := Ceiling.r_cap hf high_band
  have he := (div_le_iff₀ Cubic.width_pos).mp hn.2
  rw [Sweep.reach_eq,div_le_iff₀ (show 0 < width from Cubic.width_pos),Radial.span]
  unfold Ceiling.cap at hm
  have ha := (Reset.near_size hn).2
  unfold Cubic.width at he ha
  unfold width
  linarith only [ha,band_order,he,hm,hp]

theorem floor (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) (hx : x ∈ levels) :
    1/5 ≤ press (G t) w x :=
  (one_div_le_one_div_of_le (Ceiling.scaled_pos hn.low) (ceiling_le hn)).trans
    (Ceiling.scaled_pressure ho hn.low hw t hx).le

theorem end_area (hf : f.Valid d) (hw : Speed w) (h : ∀ x ∈ levels, 1/5 ≤ press f w x)
    (hx : x ∈ Icc (0:ℝ) 1) :
    actualMass f (1-x) ∈ Icc 0 (10*(1-x)) := by
  convert tail_bound hf hw (by norm_num : (0:ℝ)<1/5) h hx using 2
  ring

theorem gap_le (hf : f.Valid d) (hw : Speed w) (h : ∀ x ∈ levels, 1/5 ≤ press f w x) :
    gap d ≤ 10*(1-f.z sLow) := by
  rw [← actual_outside hf]
  exact (end_area hf hw h (Ico_subset_Icc_self (hf.level low_band))).2

end EndGap

end PeriodicFronts
