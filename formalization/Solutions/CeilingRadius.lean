module
public import Solutions.CeilingTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The unique exterior cap imposed by the two masses
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def residual (d r : ℝ) := |d|/width * r^2 - gap d * (1-r)

theorem monotone (hn : Near d) : StrictMonoOn (residual d) (Icc 0 1) := by
  intro x hx y _ he
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 he.le 2)
    (div_nonneg (abs_nonneg d) width_pos.le)
  have h₂ := mul_lt_mul_of_pos_left (sub_lt_sub_left he 1) hn.1
  unfold residual
  linarith only [h₁,h₂]

theorem radius (hn : Near d) :
    ∃! r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧ |d|/width * r^2 = gap d * (1-r) := by
  have hc : Continuous (residual d) :=
    (continuous_const.mul (continuous_id'.pow 2)).sub
      (continuous_const.mul (continuous_const.sub continuous_id'))
  have h₀ : residual d 0 < 0 := by simpa [residual] using hn.1
  have h₁ : 0 < residual d 1 := by
    simpa [residual] using div_pos (abs_pos.mpr (Reset.near_size hn).1.ne) width_pos
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show 0 ∈ Icc (residual d 0) (residual d 1) from ⟨h₀.le,h₁.le⟩)
  refine ⟨r,⟨⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,sub_eq_zero.mp h⟩,?_⟩
  · intro e
    exact h₀.ne ((congrArg (residual d) e).trans h)
  · intro e
    rw [← e,h] at h₁
    exact lt_irrefl _ h₁
  intro y hy
  exact (monotone hn).injOn (Ioo_subset_Icc_self hy.1) hr
    ((sub_eq_zero.mpr hy.2).trans h.symm)

theorem exterior (hn : Near d) (hf : f.Valid d)
    (hr : r ∈ Ioo (0:ℝ) 1) (he : |d|/width * r^2 = gap d * (1-r)) :
    1-f.z sLow ≤ r := by
  have hz := hf.level low_band
  apply ((monotone hn).le_iff_le (show 1-f.z sLow ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩) (Ioo_subset_Icc_self hr)).mp
  rw [residual,residual,he,sub_self,sub_nonpos,sub_sub_cancel]
  change |d|/width * (1-f.z sLow)^2 ≤ (sLow-floorS d)/width * f.z sLow
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mass_radius hf low_band) width_pos.le

theorem crossing_interior (hn : Near d) (hf : f.Valid d) (hs : s ∈ band) :
    f.z s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (hf.level hs).1 ?_,(hf.level hs).2⟩
  intro he
  have hv := inside hf hs
  rw [← he,zero_mul] at hv
  exact (abs_pos.mpr (Reset.near_size hn).1.ne).not_ge hv

end Ceiling

end PeriodicFronts
