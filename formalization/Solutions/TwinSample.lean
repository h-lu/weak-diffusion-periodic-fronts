module
public import Solutions.TwinClockForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The nonlocal sample converges along a trace, including the endpoint atoms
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

theorem sample_limit {G : ℕ → ℝ → ℝ} (hf : F.Valid d) (hw : Speed w)
    (hg : ∀ i, Growth (G i) C) (hl : ∀ x ∈ levels, Tendsto (fun i => G i x) atTop (𝓝 (g x)))
    (hx : x ∈ levels) :
    Tendsto (fun i => Reset.sample F w (G i) x) atTop (𝓝 (Reset.sample F w g x)) := by
  have ht (t : ℝ) (he : t ∈ Icc (0:ℝ) 1) : Tendsto (fun i => G i (Reset.Z F t))
      atTop (𝓝 (g (Reset.Z F t))) := hl _ (Reset.Z_mem hf he)
  have hh (i : ℕ) : ContinuousOn (fun t => G i (Reset.Z F t)) (Icc (0:ℝ) 1) :=
    (hg i).cont.comp (Reset.Z_cont hf) fun _ he => Reset.Z_mem hf he
  have hb (i : ℕ) (t : ℝ) (he : t ∈ Icc (0:ℝ) 1) :
      |G i (Reset.Z F t)| ≤ C*Green.size (F.z sLow) := by
    apply ((hg i).bound _ (Reset.Z_mem hf he)).trans
    exact mul_le_mul_of_nonneg_left (Coupling.size_le (hf.level low_band)
      ⟨(Reset.Z_mem hf he).1,hf.z_anti low_band (Cubic.level_mem he) (Cubic.level_mem he).1⟩)
      (hg i).nonneg
  have hi : Tendsto
      (fun i => ∫ t in Icc (0:ℝ) 1, Reset.coeff F w x t * G i (Reset.Z F t)) atTop
      (𝓝 (∫ t in Icc (0:ℝ) 1, Reset.coeff F w x t * g (Reset.Z F t))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => |Reset.coeff F w x t| * (C*Green.size (F.z sLow)))
      (fun i => (Reset.act_integrable hf hw hx (hh i)).aestronglyMeasurable)
      ((Reset.coeff_integrable hf hw hx).abs.mul_const _)
      (fun i => ?_) ((ae_restrict_mem measurableSet_Icc).mono
        (fun t he => (ht t he).const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t he
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i t he) (abs_nonneg _)
  exact (((ht _ (left_mem_Icc.mpr zero_le_one)).const_mul _).add
    ((ht _ (right_mem_Icc.mpr zero_le_one)).const_mul _)).add hi

theorem response_identity (hs : floorS d < sLow) (hf : Anchor d w F) (hw : Speed w)
    (hc : ContinuousOn f openLevels) (hx : x ∈ levels) :
    (∫ s in band, w s * F.j s * response F f x s) -
      F.travel w * Reset.factor F w x * Reset.sample F w (profile f) x =
      2*F.mean w 0*Moving.form w (traceValue F f) := by
  rw [response_form hf.valid hw hc hx]
  have he := Moving.form_covariance hf.valid hw hx (trace_cont hf.valid hc)
  change _ = Reset.sample F w (profile f) x * Reset.normal F w x at he
  rw [hf.constant hs hw hx] at he
  unfold Reset.normal at he
  unfold Reset.factor
  linarith only [he]

end Twin

end PeriodicFronts
