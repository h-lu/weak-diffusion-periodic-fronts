module
public import Solutions.SpeedDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A two-endpoint comparison on the full physical observation band
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
variable {w H V : ℝ → ℝ} {a b : ℝ}

theorem speed_interior (hw : Speed w) (hx : x ∈ Ioo sLow sHigh) :
    HasDerivAt w (deriv w x) x := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  exact (speed_deriv h hx).differentiableAt.hasDerivAt

theorem min_speed (hw : Speed w) :
    ∃ c ∈ Icc early sHigh,
      (∀ x ∈ Ioo sLow c, deriv w x ≤ 0) ∧
      (∀ x ∈ Ioo c sHigh, 0 ≤ deriv w x) := by
  have he := early_mem
  have hh : Icc early sHigh ⊆ band := Icc_subset_Icc he.1.le le_rfl
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr he.2.le) (hw.2.1.mono hh)
  have hv := speed_increasing_deriv hw
  refine ⟨c,hc,fun x hx => ?_,fun x hx => ?_⟩
  · have hb : x ∈ Ioo sLow sHigh := ⟨hx.1,hx.2.trans_le hc.2⟩
    rcases le_total x early with h|h
    · exact (hv hb he h).trans (speed_early hw).le
    have hi : Icc x c ⊆ band := Icc_subset_Icc hx.1.le hc.2
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope w (deriv w) hx.2
      (hw.2.1.mono hi) (fun _ hj => speed_interior hw
        ⟨hx.1.trans hj.1,hj.2.trans_le hc.2⟩)
    apply (hv hb (show z ∈ Ioo sLow sHigh from
      ⟨hx.1.trans hz.1,hz.2.trans_le hc.2⟩) hz.1.le).trans
    rw [hz']
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ⟨h,hb.2.le⟩))
      (sub_nonneg.mpr hx.2.le)
  have hl := he.1.trans_le hc.1
  have hi : Icc c x ⊆ band := Icc_subset_Icc hl.le hx.2.le
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope w (deriv w) hx.1
    (hw.2.1.mono hi) (fun _ hj => speed_interior hw
      ⟨hl.trans hj.1,hj.2.trans hx.2⟩)
  apply le_trans _ (hv (show z ∈ Ioo sLow sHigh from
    ⟨hl.trans hz.1,hz.2.trans hx.2⟩) ⟨hl.trans hx.1,hx.2⟩ hz.2.le)
  rw [hz']
  exact div_nonneg (sub_nonneg.mpr (hm ⟨hc.1.trans hx.1.le,hx.2.le⟩))
    (sub_nonneg.mpr hx.1.le)

theorem weighted_segment (hw : Speed w) (hH : ContinuousOn H band) (hV : ContinuousOn V band)
    (hd : ∀ s ∈ Ioo sLow sHigh, HasDerivAt H (V s) s)
    (ha : a ∈ band) (hb : b ∈ band) (hab : a ≤ b) (A : ℝ)
    (hs : ∀ s ∈ Ioo a b, 0 ≤ deriv w s * (H s - A)) :
    (∫ s in a..b, w s * V s) ≤ w b * (H b - A) - w a * (H a - A) := by
  have hi : Icc a b ⊆ band := Icc_subset_Icc ha.1 hb.2
  have ho : Ioo a b ⊆ Ioo sLow sHigh := Ioo_subset_Ioo ha.1 hb.2
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := w) (u' := deriv w) (v := fun s => H s - A) (v' := V) (a := a) (b := b)
    (by rw [uIcc_of_le hab]; exact hw.2.1.mono hi)
    (by rw [uIcc_of_le hab]; exact (hH.mono hi).sub continuousOn_const)
    (by rw [min_eq_left hab,max_eq_right hab]; exact fun _ hx => speed_interior hw (ho hx))
    (by rw [min_eq_left hab,max_eq_right hab]; exact fun _ hx => (hd _ (ho hx)).sub_const A)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw.2.2.2.mono_set hi))
    ((hV.mono hi).intervalIntegrable_of_Icc hab)
  rw [he]
  apply sub_le_self
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo hs

/-- The negative drift survives both endpoint terms and the whole moving
weight. The high endpoint only needs control on the last two thirds. -/
theorem weighted_negative (hw : Speed w) (hH : ContinuousOn H band) (hV : ContinuousOn V band)
    (hd : ∀ s ∈ Ioo sLow sHigh, HasDerivAt H (V s) s)
    (hl : 0 < H sLow) (hh : H sHigh < 0)
    (hu : ∀ s ∈ band, H s ≤ 14/5 * H sLow)
    (hv : ∀ s ∈ Icc early sHigh, 14/5 * H sHigh ≤ H s) :
    (∫ s in band, w s * V s) < 0 := by
  obtain ⟨c,hc,h₁,h₂⟩ := min_speed hw
  have hb : c ∈ band := ⟨early_mem.1.le.trans hc.1,hc.2⟩
  have hleft : Icc sLow c ⊆ band := Icc_subset_Icc le_rfl hb.2
  have hright : Icc c sHigh ⊆ band := Icc_subset_Icc hb.1 le_rfl
  have hi : ContinuousOn (fun x => w x * V x) band := hw.2.1.mul hV
  have ha := weighted_segment hw hH hV hd low_band hb hb.1 (14/5*H sLow)
    fun x hx => mul_nonneg_of_nonpos_of_nonpos (h₁ _ hx)
      (sub_nonpos.mpr (hu _ (hleft (Ioo_subset_Icc_self hx))))
  have he := weighted_segment hw hH hV hd hb high_band hb.2 (14/5*H sHigh)
    fun x hx => mul_nonneg (h₂ _ hx)
      (sub_nonneg.mpr (hv _ ⟨hc.1.trans hx.1.le,hx.2.le⟩))
  rw [band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le band_order.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hi.mono hleft).intervalIntegrable_of_Icc hb.1)
      ((hi.mono hright).intervalIntegrable_of_Icc hb.2)]
  obtain ⟨h₃,h₄⟩ := speed_margin hw hb
  linarith only [ha,he,mul_lt_mul_of_pos_right h₃ hl,mul_lt_mul_of_neg_right h₄ hh]

end Stationary
end PeriodicFronts
