module
public import Solutions.EndProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing variation of the response away from the initial observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem early_small (hu : 0 < u) (hq : u ≤ 1/2) (hh : v / Sweep.reach f ≤ u^3) :
    early w (Sweep.profile f v) ≤ u/2 := by
  have he := split_profile hf hv hu hq hh (Cubic.minus_int hw) (Cubic.nMinus_nonneg w)
  have ht : u^2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ hu.le (by linarith only [hq])⟩
  have ha := Cubic.minus_root hw ht
  rw [sqrt_sq hu.le] at ha
  rw [early]
  linarith only [he,ha,mul_le_mul_of_nonneg_left (Cubic.mass_bounds hw).1 hu.le,hu]

theorem late_small (hu : 0 < u) (hq : u ≤ 1/2) (hh : v / Sweep.reach f ≤ u^3) :
    late w (Sweep.profile f v) ≤ u/4 := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have he := split_profile hf hv hu hq hh (Cubic.plus_int hw) (Cubic.nPlus_nonneg w)
  have ht : u^2 ≤ c := by
    linarith only [pow_le_pow_left₀ hu.le hq 2,hc.loc.1]
  have ha := hc.plus_head le_rfl ht (sq_nonneg u) (fun _ => 1)
  simp only [one_mul] at ha
  rw [late]
  linarith only [he,ha,mul_le_mul_of_nonneg_left (Cubic.mass_bounds hw).2 hu.le,hu]

theorem back_le_early :
    back f w v (fun _ => 1) ≤ early w (Sweep.profile f v) := by
  have he := early_mono hw (bad_cont hf hv w) (Sweep.profile_cont hf hv)
    (fun _ hs => bad_le hf hw hv hs)
  simp only [back,mul_one]
  exact he.trans (mul_le_of_le_one_left
    (early_pos (fun _ hs => (profile_unit hf hv hs).1) w)
    (sub_le_self _ (share_bounds hf hw hv).1))

omit hw in
theorem front_le_late (hc : Cubic.Cut w c) :
    front f w v c (fun _ => 1) ≤ share f w v * weight f w v + late w (Sweep.profile f v) := by
  simp only [front,mul_one]
  rw [weight_parts hf hv hc]
  linarith only [early_good hf hc.speed hv,mul_nonneg (share_bounds hf hc.speed hv).1
    (late_pos (fun _ hs => (profile_unit hf hv hs).1) w)]

omit hw in
theorem small_variation (hc : Cubic.Cut w c) (hu : 0 < u) (hq : u ≤ 1/2)
    (hh : v / Sweep.reach f ≤ u^3) (hs : share f w v ≤ 2*u) :
    front f w v c (fun _ => 1) + back f w v (fun _ => 1) ≤ 4*u*weight f w v := by
  linarith only [front_le_late hf hv hc,back_le_early hf hc.speed hv,
    early_small hf hc.speed hv hu hq hh,late_small hf hc.speed hv hu hq hh,
    mul_le_mul_of_nonneg_right hs (weight_pos hf hc.speed hv).le,
    mul_le_mul_of_nonneg_left (weight_lower hf hc.speed hv).le hu.le,hu]

end EndGap

end PeriodicFronts
