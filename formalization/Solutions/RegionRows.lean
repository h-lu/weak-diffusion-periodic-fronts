module
public import Solutions.SpanRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The same transition estimates under either of the two crossing bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open LevelTransition

/-- The two independently proved sets of hypotheses giving the same
one-sided test bound. -/
def Region (d : ℝ) (f : Shape) : Prop := Near d ∨ ShortSpan f

namespace Region
variable (hf : f.Valid d)
include hf

theorem test (hn : Region d f) (hx : x ∈ levels) :
    Test (obs f x) (K (f.z sLow) x) (K (f.z sHigh) x) := by
  rcases hn with hn|hh
  · exact obs_test hf hn hx
  refine ⟨obs_cont hf x,fun _ ht => K_nonneg (Z_mem hf ht) hx,
    fun _ ht => kernel_early hf ht hx,fun t ht _ => ?_⟩
  have hz := hf.level high_band
  exact (Green.ratio_right hz (Z_mem hf ht) (Z_bounds hf ht).1 x).trans
    (mul_le_mul_of_nonneg_right (span_ratio hf hh ht) (K_nonneg hz hx))

theorem last (hn : Region d f) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) (hx : x ≤ Z f t) :
    1 ≤ 148/100*K (f.z sHigh) x :=
  hn.elim (fun ha => kernel_last_lower hf ha ht hl hx) (fun hb => span_last hf hb ht hl hx)

theorem last_distance (hn : Region d f) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    Stationary.distance (Z f t) - Stationary.distance (f.z sHigh) ≤
    (45/100)/(387/1000)*(1-t) :=
  hn.elim (fun ha => Z_last_distance hf ha ht hl)
    (fun hb => (hb t ht).trans (by linarith only [ht.2]))

variable (hw : Speed w)
include hw

theorem lower (hn : Region d f) (hy : y ∈ levels) (hx : x ∈ levels) :
    419/1000*U f w y*K (f.z sLow) x + 466/1000*V f w y*K (f.z sHigh) x ≤ Q f w y x := by
  have h := act_lower hf hw hy (test hf hn hx)
    (K_nonneg (hf.level low_band) hx) (K_nonneg (hf.level high_band) hx)
  rw [obs_zero,obs_one] at h
  unfold Q
  linarith only [h]

theorem minorant (hn : Region d f) (hy : y ∈ levels) (hx : x ∈ levels) :
    2*(1/5)*(1-x) ≤ Q f w y x := by
  refine le_trans ?_ (lower hf hw hn hy hx)
  have h₀ := sub_nonneg.mpr hx.2.le
  have hu := (U_pos hf hw hy).le
  have hv := (V_pos hf hw hy).le
  linarith only [mul_le_mul_of_nonneg_left (Green.kernel_ge (hf.level low_band) hx) hu,
    mul_le_mul_of_nonneg_left (Green.kernel_ge (hf.level high_band) hx) hv,
    mul_le_mul_of_nonneg_right (UV_bounds hf hw hy).1 h₀,h₀,mul_nonneg hv h₀]

theorem ratio (hn : Region d f) (hy : y ∈ levels)
    (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    Q f w y b ≤ 5/3 * Q f w y a := by
  let F := fun t => obs f a t - 3/5*obs f b t
  have h₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      2/5 * obs f a t ≤ F t ∧ F t ≤ obs f a t := by
    have hm : obs f b t ≤ obs f a t := Green.decreasing (Z_mem hf ht) hab
    have hp : 0 ≤ obs f b t := K_nonneg (Z_mem hf ht) hb
    unfold F
    constructor <;> linarith only [hm,hp]
  have h₁ := test hf hn ha
  have h : Test F (K (f.z sLow) a) (K (f.z sHigh) a) :=
    ⟨(obs_cont hf a).sub (continuousOn_const.mul (obs_cont hf b)),
     fun t ht => (mul_nonneg (by norm_num) (h₁.nonneg t ht)).trans (h₀ t ht).1,
     fun t ht => (h₀ t ht).2.trans (h₁.early t ht),
     fun t ht hl => (h₀ t ht).2.trans (h₁.late t ht hl)⟩
  have hl := K_nonneg (hf.level low_band) ha
  have hr := K_nonneg (hf.level high_band) ha
  have hl' := (h₀ 0 ⟨le_rfl,zero_le_one⟩).1
  have hr' := (h₀ 1 ⟨zero_le_one,le_rfl⟩).1
  rw [obs_zero] at hl'
  rw [obs_one] at hr'
  have he : 0 ≤ act f w y F :=
    (add_nonneg (mul_nonneg (by linarith only [hl,hl']) (U_pos hf hw hy).le)
      (mul_nonneg (by linarith only [hr,hr']) (V_pos hf hw hy).le)).trans
      (act_lower hf hw hy h hl hr)
  unfold F at he
  rw [act_sub (G := fun t => 3/5 * obs f b t) hf hw hy (obs_cont hf a) (continuousOn_const.mul (obs_cont hf b)),
    act_scale] at he
  unfold Q
  linarith only [he]

variable (hn : Region d f)
include hn

theorem positive (hy : y ∈ levels) (hx : x ∈ levels) : 0 ≤ Q f w y x :=
  (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le)).trans (minorant hf hw hn hy hx)

theorem norm (hy : y ∈ levels) (hx : x ∈ levels) : ‖Q f w y x‖ ≤ 4/B (f.z sLow) := by
  have hp := B_pos (levels_open (hf.level low_band))
  rw [Real.norm_of_nonneg (positive hf hw hn hy hx)]
  exact (Q_upper hf hw hy hx).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ hx.1))

local notation "lv" => volume.restrict (Ico (0:ℝ) 1)

theorem normalized : Rows (Q f w) 1 (4/B (f.z sLow)) := by
  have hp := B_pos (levels_open (hf.level low_band))
  refine ⟨by positivity,?_,?_,fun _ hy _ hx => positive hf hw hn hy hx,
    fun _ hy _ hx => Q_upper hf hw hy hx,fun _ hy => Q_total hf hw hy⟩
  · have hm : AEStronglyMeasurable (Function.uncurry (Q f w)) ((lv).prod lv) := by
      rw [Measure.prod_restrict]
      exact (Q_cont hf hw).aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ico)
    exact (integrable_const (μ := (lv).prod lv) (4/B (f.z sLow))).mono' hm
      (ae_pair.mono fun _ h => norm hf hw hn h.1 h.2)
  intro x hx
  exact (integrable_const (μ := lv) (4/B (f.z sLow))).mono'
    ((Q_col_cont hf hw x hx).aestronglyMeasurable measurableSet_Ico)
    (ae_level.mono fun _ hy => norm hf hw hn hy hx)

end Region

end Reset

end PeriodicFronts
