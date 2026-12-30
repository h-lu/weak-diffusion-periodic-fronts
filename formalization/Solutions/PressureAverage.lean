module
public import Solutions.ObservationKernel
public import Solutions.HarmonicBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control and spatial continuity of the two pressure moments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable (hf : f.Valid d)
include hf

theorem pressure_limits : ∃ k M : ℝ, 0 < k ∧ 0 < M ∧
    ∀ s ∈ band, ∀ y ∈ levels, f.P s y ∈ Icc k M := by
  obtain ⟨u,v,hu,hv,h⟩ := hf.1.2.2.2.2.2.2
  refine ⟨1/v,1/u,one_div_pos.mpr hv,one_div_pos.mpr hu,fun s hs y hy => ?_⟩
  obtain ⟨ha,hb⟩ := (h s hs).1 y hy
  exact ⟨one_div_le_one_div_of_le (hu.trans_le ha) hb,one_div_le_one_div_of_le hu ha⟩

theorem pressure_cont (hs : s ∈ band) : ContinuousOn (f.P s) levels :=
  continuousOn_const.div (B_cont.continuousOn.mul (hf.vel_cont s))
    (fun _ hy => ((hf.frozen_at hs).1 _ hy).ne')

variable (hw : Speed w)
include hw

theorem typical (hs : s ∈ band) : 0 < w s * f.j s :=
  mul_pos (hw.2.2.1 _ hs) (hf.j_pos hs)

theorem power_cont (n : ℕ) (hy : y ∈ levels) :
    ContinuousOn (fun s => w s*f.j s*(f.P s y)^n) band :=
  (hf.travel_cont hw).mul ((hf.P_cont hy).pow n)

theorem spatial_moment (n : ℕ) :
    ContinuousOn (fun y => (∫ s in band, w s*f.j s*(f.P s y)^n) / f.travel w) levels := by
  obtain ⟨_,M,_,hM,hp⟩ := pressure_limits hf
  apply ContinuousOn.div_const
  refine continuousOn_of_dominated (bound := fun s => w s*f.j s*M^n)
    (fun _ hy => (power_cont hf hw n hy).aestronglyMeasurable measurableSet_Icc)
    (fun _ hy => ?_) ((hf.travel_integrable hw).mul_const _) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet band from measurableSet_Icc)] with s hs
    have ha := typical hf hw hs
    have hb := hf.P_pos hs hy
    rw [Real.norm_of_nonneg (mul_nonneg ha.le (pow_nonneg hb.le _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (hp s hs _ hy).2 n) ha.le
  filter_upwards [ae_restrict_mem (show MeasurableSet band from measurableSet_Icc)] with s hs
  exact continuousOn_const.mul ((pressure_cont hf hs).pow _)

theorem mean_spatial : ContinuousOn (f.mean w) levels := by
  simpa only [pow_one] using! spatial_moment hf hw 1

theorem second_spatial : ContinuousOn (f.second w) levels := spatial_moment hf hw 2

theorem second_limits : ∃ k M : ℝ, 0 < k ∧ 0 < M ∧
    ∀ y ∈ levels, f.second w y ∈ Icc k M := by
  obtain ⟨a,b,ha,hb,h⟩ := pressure_limits hf
  refine ⟨a^2,b^2,by positivity,by positivity,fun y hy => ?_⟩
  have ht := hf.travel_pos hw
  have hi := (power_cont hf hw 2 hy).integrableOn_compact (μ := volume) (show IsCompact band from isCompact_Icc)
  have hj := hf.travel_integrable hw
  rw [mem_Icc]
  unfold Shape.second
  constructor
  · rw [le_div_iff₀ ht,mul_comm,Shape.travel,← integral_mul_const]
    exact setIntegral_mono_on (hj.mul_const _) hi measurableSet_Icc
      (fun s hs => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (h s hs y hy).1 2) (typical hf hw hs).le)
  rw [div_le_iff₀ ht,mul_comm (b^2),Shape.travel,← integral_mul_const]
  exact setIntegral_mono_on hi (hj.mul_const _) measurableSet_Icc
    (fun s hs => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hf.P_pos hs hy).le (h s hs y hy).2 2) (typical hf hw hs).le)

theorem second_pos (hy : y ∈ levels) : 0 < f.second w y := by
  obtain ⟨k,_,hk,_,h⟩ := second_limits hf hw
  exact hk.trans_le (h _ hy).1

end Reset

end PeriodicFronts
