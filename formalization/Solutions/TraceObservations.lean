module
public import Solutions.TraceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided observations with a separate early and late estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U F : ℝ → ℝ}

structure Limits (F : ℝ → ℝ) (a H X : ℝ) : Prop where
  pos : 0 ≤ a
  cont : ContinuousOn F band
  early : ∀ t ∈ Ioo (0:ℝ) 1, F (Cubic.level t) ≤ a*(H+X*Reset.extent t)
  late : ∀ t ∈ Ioc (0:ℝ) 1, 387/1000 ≤ t → F (Cubic.level t) ≤ a*H

theorem Limits.top (h : Limits F a H X) : F sHigh ≤ a*H := by
  simpa only [Cubic.level_one] using h.late 1 ⟨zero_lt_one,le_rfl⟩ (by norm_num)

theorem crossing_small (hn : Near d) (hf : f.Valid d) (ht : t ∈ Icc (0:ℝ) 1)
    (hl : 387/1000 ≤ t) : Reset.Z f t ≤ 4/5 := by
  have hh := (Reset.Z_mem hf ht).1
  have hi := Reset.crossing_scale hf hn ht
  unfold B at hi
  nlinarith only [mul_le_mul_of_nonneg_right hl hh,hi,sq_nonneg (Reset.Z f t-4/5)]

theorem obs_limits (hn : Near d) (hf : f.Valid d) (ha : 0 ≤ a)
    (h : controls (f.z sLow) U a) (hF : ContinuousOn F band)
    (he : ∀ s ∈ band, F s = U (f.z s)) :
    Limits F a (1178/1000) (216/1000) := by
  have hz := hf.level low_band
  have hp := (Ceiling.crossing_interior hn hf low_band).1
  have hi {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Reset.Z f t ∈ Icc 0 (f.z sLow) :=
    ⟨(Reset.Z_mem hf ht).1,(Reset.Z_bounds hf ht).2⟩
  refine ⟨ha,hF,?_,?_⟩
  · intro t ht
    have hj := Ioo_subset_Icc_self ht
    rw [he _ (Cubic.level_mem hj)]
    refine (h _ (hi hj) _ (height_pos (Reset.Z_mem hf hj)) (linear_diag hz hp (hi hj))).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Reset.Z_distance hf hn (Ioo_subset_Ioc_self ht)) (by norm_num))) ha
  intro t ht hl
  have hj := Ioc_subset_Icc_self ht
  rw [he _ (Cubic.level_mem hj)]
  exact h _ (hi hj) _ (by norm_num) (short_diag hz hp (hi hj) (crossing_small hn hf hj hl))

open TrialFlow

theorem signed_limits (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    ∃ a b, a^2+b^2 ≤ (TrialFlow.trial d f w).Ni^2 ∧
      Limits (TrialFlow.signal f w) a (1178/1000) (216/1000) ∧
      Limits (fun s => -TrialFlow.signal f w s) b (1178/1000) (216/1000) := by
  obtain ⟨a,b,ha,hb,h,h₁,h₂⟩ := split_cost (regularity hr) (hf.level low_band)
    (Ceiling.crossing_interior hn hf low_band).1 (field_end hf w)
  rw [interior hf hr] at h
  exact ⟨_,_,h,obs_limits hn hf ha h₁ (signal_cont hf hw)
    (fun _ hs => (field_signal hf _ hs).symm),obs_limits hn hf hb h₂ (signal_cont hf hw).neg
      (fun _ hs => congrArg Neg.neg (field_signal hf _ hs).symm)⟩

end TraceCost

end PeriodicFronts
