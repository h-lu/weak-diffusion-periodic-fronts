module
public import Solutions.LimitMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Displacement at the observation and common-clock comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

/-- The observations of every realized limit lie uniformly below the
degenerate end, even though the constant may depend on the trajectory. -/
theorem cut_of_occurs (hs : floorS d < sLow) (ho : Occurs d G) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ s ∈ band, 1/arcWeight ((G t).z s) ≤ C := by
  obtain ⟨_,_,k,M,H,hh,he⟩ := ho.extract hs
  have hk := ((hh.readout 0).read _ low_band).pos
  refine ⟨1/√k,by positivity,fun t s hb => ?_⟩
  rw [← (he t).2.2.2 hb]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk)
    (Real.sqrt_le_sqrt (((hh.readout t).read _ hb).cut))

theorem zero_crossing (hf : f.Valid 0) (hs : s ∈ band) : f.z s = 0 := by
  have hc := hf.crossing hs
  rw [Shape.positionAt,hf.position s (hf.level hs),abs_zero] at hc
  exact (hf.pos_inc hs).injOn (hf.level hs) zero_level
    (hc.trans (shapePosition_zero _ _).symm)

theorem zero_shift (hf : f.Valid 0) (hs : s ∈ band) : f.r s = s := by
  have he := hf.active hs
  rw [zero_crossing hf hs,Stationary.M_origin] at he
  simpa [B,floorS] using he

theorem zero_clock (hf : f.Valid 0) (hg : g.Valid 0) : EqOn f.j g.j band := by
  intro s hs
  rw [Shape.j,Shape.j,zero_crossing hf hs,zero_crossing hg hs]

theorem clock_shift (hf : f.Valid d) (hg : g.Valid d) (hj : EqOn f.j g.j band)
    (hs : s ∈ band) : f.r s - g.r s = f.r sLow - g.r sLow := by
  rcases hs.1.eq_or_lt with h|h
  · rw [h]
  have hm : Icc sLow s ⊆ band := Icc_subset_Icc le_rfl hs.2
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope (fun t => f.r t - g.r t)
    (fun _ => 0) h ((hf.r_cont.sub hg.r_cont).mono hm) (by
      intro z hz
      have ho : z ∈ Ioo sLow sHigh := ⟨hz.1,hz.2.trans_le hs.2⟩
      exact ((hf.shift_rate ho).fun_sub (hg.shift_rate ho)).congr_deriv
        (sub_eq_zero.mpr (hj (Ioo_subset_Icc_self ho))))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right (sub_pos.mpr h).ne')

namespace Peak
variable (hm : Peak δ f g x) (hf : f.Valid d) (hg : g.Valid d)
include hm hf hg

theorem offset_bound (hs : s ∈ band) (hδ : 0 < δ)
    (hc : 1/arcWeight (f.z s) ≤ c) :
    -(c*δ) ≤ below δ f g x + (f.r s - g.r s) := by
  have h₁ := (hg.2.2 s hs _ (hf.level hs)).2.1
  rw [← hf.active hs,sub_le_sub_iff_right] at h₁
  have h₂ := le_of_mul_le_mul_left h₁ (B_pos (levels_open (hf.level hs)))
  have h₃ := hm.2 _ (hf.level hs)
  rw [below,div_eq_mul_one_div δ] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hc hδ.le]

theorem shift_curvature (s : ℝ) :
    (below δ f g x + (f.r s-g.r s))*B x + δ/(2*arcWeight x) ≤
      B x * f.vel s x - B x * g.vel s x := by
  unfold Shape.vel
  linarith only [hm.curvature hf hg]

theorem weak (hs : s ∈ band) (hδ : 0 < δ) (hc : 1/arcWeight (f.z s) ≤ c) :
    -(c*δ) ≤ B x * f.vel s x - B x * g.vel s x := by
  have hb := B_pos (levels_open hm.1)
  have ha := arcWeight_pos (levels_open hm.1)
  have hp := one_div_pos.mpr (arcWeight_pos (levels_open (hf.level hs)))
  linarith only [hm.shift_curvature hf hg s,
    mul_le_mul_of_nonneg_right (hm.offset_bound hf hg hs hδ hc) hb.le,
    mul_le_mul_of_nonneg_left (B_le_one x) (mul_pos (hp.trans_le hc) hδ).le,
    div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 2) ha)]

theorem strong (hδ : 0 < δ) (ha : 0 < a)
    (ht : (4*a^3)*δ ≤ below δ f g x + (f.r s-g.r s)) :
    a*δ ≤ B x * f.vel s x - B x * g.vel s x := by
  apply le_trans _ (hm.shift_curvature hf hg s)
  have hb := B_pos (levels_open hm.1)
  have hc := arcWeight_pos (levels_open hm.1)
  have hu := mul_le_mul_of_nonneg_right ht hb.le
  rcases le_total (2*a*arcWeight x) 1 with h|h
  · have he : a*δ ≤ δ/(2*arcWeight x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h hδ.le]
    exact he.trans (le_add_of_nonneg_left ((by positivity : 0 ≤ 4*a^3*δ*B x).trans hu))
  have he : 1 ≤ 4*a^2*B x := by
    rw [← arcWeight_sq (levels_open hm.1)]
    linarith only [pow_le_pow_left₀ zero_le_one h 2]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos ha hδ).le,hu,
    div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 2) hc)]

end Peak

end Entire

end PeriodicFronts
