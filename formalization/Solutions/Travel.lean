module
public import Solutions.TrackIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The duration, mean and stationary normalization of valid shapes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f : Shape} {w : ℝ → ℝ} {s : ℝ}

theorem band_positive {g : ℝ → ℝ} (hc : ContinuousOn g band)
    (hp : ∀ s ∈ band, 0 < g s) : 0 < ∫ s in band, g s := by
  have he : band ⊆ Function.support g := fun x hx => (hp x hx).ne'
  have hi : IntegrableOn g band := hc.integrableOn_compact isCompact_Icc
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi,inter_eq_self_of_subset_right he]
  · rw [band,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr band_order)
  exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => (hp x hx).le

namespace Plan.Shape.Valid
variable (h : f.Valid d)
include h

theorem j_cont : ContinuousOn f.j band :=
  continuousOn_const.div (B_cont.comp_continuousOn h.1.2.2.2.2.2.1)
    (fun _ hs => (B_pos (levels_open (h.level hs))).ne')

theorem j_pos (hs : s ∈ band) : 0 < f.j s :=
  one_div_pos.mpr (B_pos (levels_open (h.level hs)))

theorem P_cont (hy : y ∈ levels) : ContinuousOn (fun s => f.P s y) band :=
  continuousOn_const.div (continuousOn_const.mul
    (continuousOn_const.add h.1.2.2.2.2.1)) (fun _ hs => ((h.frozen_at hs).1 y hy).ne')

theorem P_pos (hs : s ∈ band) (hy : y ∈ levels) : 0 < f.P s y :=
  one_div_pos.mpr ((h.frozen_at hs).1 _ hy)

variable (hw : Speed w)
include hw

theorem travel_cont : ContinuousOn (fun s => w s*f.j s) band := hw.2.1.mul h.j_cont

theorem travel_pos : 0 < f.travel w :=
  band_positive (h.travel_cont hw) (fun _ hs => mul_pos (hw.2.2.1 _ hs) (h.j_pos hs))

theorem travel_integrable : IntegrableOn (fun s => w s*f.j s) band :=
  (h.travel_cont hw).integrableOn_compact isCompact_Icc

theorem mean_cont (hy : y ∈ levels) :
    ContinuousOn (fun s => w s*f.j s*f.P s y) band :=
  (h.travel_cont hw).mul (h.P_cont hy)

theorem mean_integrable (hy : y ∈ levels) :
    IntegrableOn (fun s => w s*f.j s*f.P s y) band :=
  (h.mean_cont hw hy).integrableOn_compact isCompact_Icc

theorem mean_pos (hy : y ∈ levels) : 0 < f.mean w y :=
  div_pos (band_positive (h.mean_cont hw hy) (fun _ hs =>
    mul_pos (mul_pos (hw.2.2.1 _ hs) (h.j_pos hs)) (h.P_pos hs hy))) (h.travel_pos hw)

theorem mean_mul (y : ℝ) : f.travel w * f.mean w y = ∫ s in band, w s*f.j s*f.P s y := by
  rw [Shape.mean,mul_div_cancel₀ _ (h.travel_pos hw).ne']

theorem stationary (he : ∀ y ∈ levels, f.mean w y = f.mean w 0) :
    StationaryShape f.u f.r f.z w (f.travel w) := by
  have hi := h.travel_integrable hw
  simp only [j,mul_one_div] at hi
  refine ⟨hi,?_,_,h.mean_pos hw zero_level,fun y hy => ?_⟩
  · simp only [travel,j,mul_one_div]
  have ht := h.mean_integrable hw hy
  have hm := (h.mean_mul hw y).symm
  rw [he _ hy,mul_comm] at hm
  simp only [j,P,mul_one_div] at ht hm
  exact ⟨ht,hm⟩

end Plan.Shape.Valid
end PeriodicFronts
