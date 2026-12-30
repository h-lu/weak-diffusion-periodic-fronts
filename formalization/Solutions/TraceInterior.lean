module
public import Solutions.TraceRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar majorant criterion for the entire first entropy contribution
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

open TrialFlow

theorem first_upper (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (hx : x ∈ Icc 0 (f.z sLow)) (he : press f w x = project d f w)
    {R : ℝ → ℝ} (hR : IntegrableOn R (Ico 0 (f.z sLow)))
    (hb : ∀ y ∈ Ico 0 (f.z sLow), ∀ p ∈ uIcc (project d f w) (press f w y),
      0 < p → rowRate f w x y p ≤ R y) :
    2 * (TrialFlow.trial d f w).first ≤
      (TrialFlow.trial d f w).Ni^2 * ∫ y in Ico 0 (f.z sLow), R y := by
  change 2 * (∫ y in Ico 0 (f.z sLow), firstRow d f w y) ≤ _
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_mono_on ((first_int hf hw).const_mul 2) (hR.const_mul _)
    measurableSet_Ico (fun y hy => ?_)
  obtain ⟨p,hp,h₀,hh⟩ := row_rank hn hf hw hr hx he (Ico_subset_Icc_self hy)
  exact hh.trans (mul_le_mul_of_nonneg_left (hb _ hy _ hp h₀) (sq_nonneg _))

theorem row_coarse (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hy : y ∈ levels) (hp : 0 < p) (x : ℝ) :
    rowRate f w x y p ≤ 2*ceiling f * √(separation (f.z sLow) y x) := by
  have hv := velocity_pos hf hw (levels_open hy) hp
  have he := (abs_le.mp (pairing_bound hn hf hw hv (stepTest (f.z sLow) y x))).2
  have hu := mul_le_mul_of_nonneg_right (dualRate_le hf hw hv)
    (sqrt_nonneg (separation (f.z sLow) y x))
  dsimp only [rowRate,separation] at *
  linarith only [he,hu]

theorem separation_size (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z)
    (hy : y ∈ Icc 0 z) : separation z x y ≤ distance z := by
  have hm {a : ℝ} (h : a ∈ Icc 0 z) : distance a ∈ Icc 0 (distance z) :=
    ⟨Reset.distance_nonneg (shorter hz h),
      Reset.distance_inc.monotoneOn (shorter hz h) hz h.2⟩
  refine (separation_bound hz hp hx hy).trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [(hm hx).1,(hm hy).2]
  linarith only [(hm hx).2,(hm hy).1]

theorem first_size (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    2 * (TrialFlow.trial d f w).first ≤
      2*ceiling f * √(distance (f.z sLow)) * f.z sLow * (TrialFlow.trial d f w).Ni^2 := by
  obtain ⟨x,hx,he⟩ := (project_spec hf hw).1
  refine (first_upper hn hf hw hr hx he (R := fun _ => 2*ceiling f * √(distance (f.z sLow)))
    (integrableOn_const measure_Ico_lt_top.ne) ?_).trans_eq ?_
  · intro y hy p _ hp
    exact (row_coarse hn hf hw (short (hf.level low_band) hy) hp x).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (separation_size (hf.level low_band)
        (Ceiling.crossing_interior hn hf low_band).1 (Ico_subset_Icc_self hy) hx))
          (mul_nonneg zero_le_two (ceiling_nonneg _)))
  rw [setIntegral_const,Measure.real,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal (hf.level low_band).1,smul_eq_mul]
  ring

end TraceCost

end PeriodicFronts
