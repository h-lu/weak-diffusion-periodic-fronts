module
public import Solutions.ResetCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A positive transition from the signed observation law
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

def obs (f : Shape) (x t : ℝ) := K (Z f t) x
def Q (f : Shape) (w : ℝ → ℝ) (y x : ℝ) := act f w y (obs f x)

@[simp] theorem obs_zero (f : Shape) (x : ℝ) : obs f x 0 = K (f.z sLow) x := by simp [obs]
@[simp] theorem obs_one (f : Shape) (x : ℝ) : obs f x 1 = K (f.z sHigh) x := by simp [obs]

theorem K_nonneg (hy : y ∈ levels) (hx : x ∈ levels) : 0 ≤ K y x :=
  (sub_nonneg.mpr hx.2.le).trans (Green.kernel_ge hy hx)

variable (hf : f.Valid d)
include hf

theorem obs_cont (x : ℝ) : ContinuousOn (obs f x) (Icc 0 1) := by
  unfold obs K
  exact (continuousOn_const.mul ((continuousOn_const.sub (Z_cont hf)).inf
    continuousOn_const)).div (B_cont.comp_continuousOn (Z_cont hf))
      (fun _ ht => (B_pos (levels_open (Z_mem hf ht))).ne')

theorem obs_test (hn : Near d) (hx : x ∈ levels) :
    Test (obs f x) (K (f.z sLow) x) (K (f.z sHigh) x) :=
  ⟨obs_cont hf x,fun _ ht => K_nonneg (Z_mem hf ht) hx,fun _ ht => kernel_early hf ht hx,
   fun _ ht hl => kernel_late hf hn ht hl hx⟩

variable (hw : Speed w)
include hw

theorem Q_lower (hn : Near d) (hy : y ∈ levels) (hx : x ∈ levels) :
    419/1000*U f w y*K (f.z sLow) x + 466/1000*V f w y*K (f.z sHigh) x ≤ Q f w y x := by
  have h := act_lower hf hw hy (obs_test hf hn hx)
    (K_nonneg (hf.level low_band) hx) (K_nonneg (hf.level high_band) hx)
  rw [obs_zero,obs_one] at h
  unfold Q
  linarith only [h]

theorem Q_common (hn : Near d) (hy : y ∈ levels) (hx : x ∈ levels) :
    2*(1/5)*(1-x) ≤ Q f w y x := by
  refine le_trans ?_ (Q_lower hf hw hn hy hx)
  have h₀ := sub_nonneg.mpr hx.2.le
  have hu := (U_pos hf hw hy).le
  have hv := (V_pos hf hw hy).le
  linarith only [mul_le_mul_of_nonneg_left (Green.kernel_ge (hf.level low_band) hx) hu,
    mul_le_mul_of_nonneg_left (Green.kernel_ge (hf.level high_band) hx) hv,
    mul_le_mul_of_nonneg_right (UV_bounds hf hw hy).1 h₀,h₀,mul_nonneg hv h₀]

/-- Apply the same estimate to the complement of a bounded positive test. -/
theorem act_upper {F : ℝ → ℝ} (hy : y ∈ levels) (hF : ContinuousOn F (Icc 0 1))
    (ha : 0 ≤ a) (hh : ∀ t ∈ Icc (0:ℝ) 1, F t ∈ Icc 0 a) : act f w y F ≤ 2*a := by
  have h : Test (fun t => a - F t) a a := by
    refine ⟨continuousOn_const.sub hF,fun t ht => sub_nonneg.mpr (hh t ht).2,
      fun t ht => by linarith only [ha,(hh t ht).1],fun t ht _ => ?_⟩
    linarith only [(hh t ht).1,mul_nonneg (sub_nonneg.mpr ht.2) ha]
  have he := act_lower hf hw hy h ha ha
  rw [act_sub hf hw hy continuousOn_const hF,act_const hf hw hy] at he
  have hu := (U_pos hf hw hy).le
  have hv := (V_pos hf hw hy).le
  linarith only [he,mul_nonneg (h.nonneg _ ⟨le_rfl,zero_le_one⟩) hu,
    mul_nonneg (h.nonneg _ ⟨zero_le_one,le_rfl⟩) hv,
    mul_le_mul_of_nonneg_right (UV_bounds hf hw hy).2 ha,mul_nonneg hu ha,ha]

theorem Q_upper (hy : y ∈ levels) (hx : x ∈ levels) :
    Q f w y x ≤ 4/B (f.z sLow)*(1-x) := by
  have h₀ := B_pos (levels_open (hf.level low_band))
  have h : 0 ≤ 2/B (f.z sLow)*(1-x) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hx.2.le)
  exact (act_upper hf hw hy (obs_cont hf x) h (fun _ ht =>
    ⟨K_nonneg (Z_mem hf ht) hx,kernel_dom hf ht hx⟩)).trans_eq (by ring)

theorem Q_ratio (hn : Near d) (hy : y ∈ levels)
    (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    Q f w y b ≤ 5/3 * Q f w y a := by
  let F := fun t => obs f a t - 3/5*obs f b t
  have h₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      2/5 * obs f a t ≤ F t ∧ F t ≤ obs f a t := by
    have hm : obs f b t ≤ obs f a t := Green.decreasing (Z_mem hf ht) hab
    have hp : 0 ≤ obs f b t := K_nonneg (Z_mem hf ht) hb
    unfold F
    constructor <;> linarith only [hm,hp]
  have h₁ := obs_test hf hn ha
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

end Reset

end PeriodicFronts
