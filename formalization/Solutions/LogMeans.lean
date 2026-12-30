module
public import Solutions.OffsetRatio
public import Solutions.SpeedIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Monotone logarithmic secants at the physical displacements
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary

def logSlope (a b : ℝ) := (Real.log b-Real.log a)/(b-a)

theorem log_bounds {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    1/b ≤ logSlope a b ∧ logSlope a b ≤ 1/a := by
  have hp := ha.trans hb
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hp)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div ha.ne' hp.ne'] at h₁
  rw [Real.log_div hp.ne' ha.ne'] at h₂
  unfold logSlope
  rw [le_div_iff₀ (sub_pos.mpr hb),div_le_iff₀ (sub_pos.mpr hb)]
  rw [show 1/b*(b-a) = 1-a/b from by field_simp,
    show 1/a*(b-a) = b/a-1 from by field_simp]
  constructor <;> linarith only [h₁,h₂]

theorem log_anti {a b c e : ℝ} (ha : 0 < a) (hab : a < b) (hce : c < e)
    (hac : a ≤ c) (hbe : b ≤ e) : logSlope c e ≤ logSlope a b := by
  have hc := ha.trans_le hac
  have hb := ha.trans hab
  have he := hc.trans hce
  have hae := hac.trans_lt hce
  calc
    _ ≤ logSlope a e := by
      rcases hac.eq_or_lt with rfl|h
      · exact le_rfl
      have hh := strictConcaveOn_log_Ioi.secant_strict_mono (show e ∈ Ioi (0:ℝ) from he)
        ha hc hae.ne hce.ne h
      unfold logSlope
      rw [← neg_sub c e,← neg_sub (Real.log c) (Real.log e),neg_div_neg_eq,
        ← neg_sub a e,← neg_sub (Real.log a) (Real.log e),neg_div_neg_eq]
      exact hh.le
    _ ≤ _ := by
      rcases hbe.eq_or_lt with rfl|h
      · exact le_rfl
      exact (strictConcaveOn_log_Ioi.secant_strict_mono (show a ∈ Ioi (0:ℝ) from ha)
        hb he hab.ne' hae.ne' h).le

variable {f g : Shape} {w : ℝ → ℝ} {s : ℝ}

def balance (f g : Shape) (w : ℝ → ℝ) (y s : ℝ) :=
  Real.log (f.vel s y) - Real.log (g.vel s y) -
    g.mean w 0 * B y * (f.vel s y - g.vel s y)

def secant (f g : Shape) (w : ℝ → ℝ) (y s : ℝ) :=
  logSlope (g.vel s y) (f.vel s y) - g.mean w 0 * B y

namespace TestLevel
variable (h : TestLevel f g y) (hf : Anchor d w f) (hg : Anchor d w g)
  (hs : floorS d < sLow) (hw : Speed w) (hc : g.mean w 0 ≤ f.mean w 0)
include h

theorem factor (w : ℝ → ℝ) (hb : s ∈ band) :
    balance f g w y s = secant f g w y s * (f.vel s y-g.vel s y) := by
  unfold balance secant logSlope
  rw [sub_mul,div_mul_cancel₀ _ (sub_pos.mpr (h.positive _ hb)).ne']

include hf hg

theorem monotone : AntitoneOn (secant f g w y) band := by
  intro a ha b hb hab
  unfold secant
  apply sub_le_sub _ le_rfl
  refine log_anti (hg.valid.vel_pos ha h.level) (h.positive _ ha) (h.positive _ hb) ?_ ?_
  · unfold Shape.vel
    linarith only [hg.valid.r_strict.monotoneOn ha hb hab]
  unfold Shape.vel
  linarith only [hf.valid.r_strict.monotoneOn ha hb hab]

include hs hw hc

theorem end_signs :
    0 < secant f g w y sLow ∧ secant f g w y sHigh < 0 := by
  have hl := log_bounds (hg.valid.vel_pos low_band h.level) (h.positive _ low_band)
  have hr := log_bounds (hg.valid.vel_pos high_band h.level) (h.positive _ high_band)
  have hp := B_pos (levels_open h.level)
  refine ⟨sub_pos.mpr (lt_of_lt_of_le ?_ hl.1),sub_neg.mpr (hr.2.trans_lt ?_)⟩
  · rw [lt_div_iff₀ (hf.valid.vel_pos low_band h.level)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le)
      (hf.valid.vel_pos low_band h.level).le).trans_lt (hf.harmonic hs hw h.level).1
  rw [div_lt_iff₀ (hg.valid.vel_pos high_band h.level)]
  exact (hg.harmonic hs hw h.level).2

theorem comparisons :
    0 < balance f g w y sLow ∧ balance f g w y sHigh < 0 ∧
    (∀ s ∈ band, balance f g w y s ≤ 14/5*balance f g w y sLow) ∧
    ∀ s ∈ Icc early sHigh, 14/5*balance f g w y sHigh ≤ balance f g w y s := by
  obtain ⟨hl,hr⟩ := h.end_signs hf hg hs hw hc
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.factor w low_band]
    exact mul_pos hl (sub_pos.mpr (h.positive _ low_band))
  · rw [h.factor w high_band]
    exact mul_neg_of_neg_of_pos hr (sub_pos.mpr (h.positive _ high_band))
  · intro s hb
    rw [h.factor w hb,h.factor w low_band,mul_left_comm (14/5:ℝ)]
    exact (mul_le_mul_of_nonneg_right (h.monotone hf hg low_band hb hb.1)
      (sub_nonneg.mpr (h.positive _ hb).le)).trans
        (mul_le_mul_of_nonneg_left (h.lower _ hb) hl.le)
  intro s hb
  have hm : s ∈ band := ⟨early_mem.1.le.trans hb.1,hb.2⟩
  rw [h.factor w hm,h.factor w high_band,mul_left_comm (14/5:ℝ)]
  exact (mul_le_mul_of_nonpos_left (h.upper _ hb) hr.le).trans
    (mul_le_mul_of_nonneg_right (h.monotone hf hg hm high_band hb.2)
      (sub_nonneg.mpr (h.positive _ hm).le))

end TestLevel
end Stationary
end PeriodicFronts
