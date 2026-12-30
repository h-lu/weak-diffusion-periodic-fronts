module
public import Solutions.EndMismatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Concentration of the profile at early observation times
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

theorem profile_small (hf : f.Valid d) (hv : 0 < v) (hu : 0 < u)
    (hh : v / Sweep.reach f ≤ u^3) (ht : t ∈ Icc (u^2) 1) :
    Sweep.profile f v (Cubic.level t) ≤ u := by
  have hd := reach_pos hf
  have ht0 := (sq_nonneg u).trans ht.1
  refine (profile_growth hf hv ⟨ht0,ht.2⟩).trans ?_
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hv (mul_nonneg ht0 hd.le))]
  have he := (div_le_iff₀ hd).mp hh
  linarith only [he,mul_nonneg hv.le ht0,mul_pos hu hv,
    mul_le_mul_of_nonneg_right ht.1 (mul_pos hu hd).le]

theorem split_profile {n : ℝ → ℝ} (hf : f.Valid d) (hv : 0 < v)
    (hu : 0 < u) (hq : u ≤ 1/2) (hh : v / Sweep.reach f ≤ u^3)
    (hi : IntegrableOn n (Icc (0:ℝ) 1)) (hn : ∀ x, 0 ≤ n x) :
    (∫ t in (0:ℝ)..1, Sweep.profile f v (Cubic.level t) * n t) ≤
      (∫ t in (0:ℝ)..u^2, n t) + u * ∫ t in (0:ℝ)..1, n t := by
  have ha := sq_nonneg u
  have hb : u^2 ≤ 1 := pow_le_one₀ hu.le (by linarith only [hq])
  have hi' := hi.continuousOn_mul (Reset.compose_level (Sweep.profile_cont hf hv)) isCompact_Icc
  have hj := Cubic.on_segment hi' le_rfl hb ha
  have hk := Cubic.on_segment hi' ha le_rfl hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hk]
  apply add_le_add
  · refine intervalIntegral.integral_mono_on ha hj (Cubic.on_segment hi le_rfl hb ha) ?_
    exact fun t ht => mul_le_of_le_one_left (hn t)
      (profile_unit hf hv (Cubic.level_mem ⟨ht.1,ht.2.trans hb⟩)).2
  have he := intervalIntegral.integral_mono_interval ha hb le_rfl
    (Eventually.of_forall hn) (Cubic.on_segment hi le_rfl le_rfl zero_le_one)
  apply le_trans _ (mul_le_mul_of_nonneg_left he hu.le)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hb hk ((Cubic.on_segment hi ha le_rfl hb).const_mul u)
    (fun t ht => mul_le_mul_of_nonneg_right (profile_small hf hv hu hh ht) (hn t))

end EndGap

end PeriodicFronts
