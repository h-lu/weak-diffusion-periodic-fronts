module
public import Solutions.CeilingMass
public import Solutions.MovingRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized reciprocal averages for the trial velocity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


def disp (f : Shape) (s : ℝ) := (f.r s - f.r sLow)/width
def recip (f : Shape) (b v s : ℝ) := 1 / (v+b*disp f s)
def avg (f : Shape) (w : ℝ → ℝ) (F : ℝ → ℝ) := total f w F / f.travel w
def mean (f : Shape) (w : ℝ → ℝ) (b v : ℝ) := avg f w (recip f b v)
def sqMean (f : Shape) (w : ℝ → ℝ) (b v : ℝ) :=
  avg f w (fun s => recip f b v s ^ 2)

variable {F H : ℝ → ℝ} (hf : f.Valid d) (hw : Speed w)

theorem disp_low (f : Shape) : disp f sLow = 0 := by simp [disp]

include hf

theorem disp_cont : ContinuousOn (disp f) band :=
  (hf.r_cont.sub continuousOn_const).div_const _

theorem disp_inc : StrictMonoOn (disp f) band :=
  fun _ hs _ ht h => div_lt_div_of_pos_right (sub_lt_sub_right
    (hf.r_strict hs ht h) _) width_pos

theorem disp_nonneg (hs : s ∈ band) : 0 ≤ disp f s := by
  rw [← disp_low f]
  exact (disp_inc hf).monotoneOn low_band hs hs.1

theorem disp_pos : 0 < disp f sHigh := div_pos (span_pos hf) width_pos

theorem disp_deriv (hs : s ∈ Ioo sLow sHigh) :
    HasDerivAt (disp f) (f.j s / width) s :=
  ((hf.shift_rate hs).sub_const _).div_const _

theorem denom_pos (hb : 0 ≤ b) (hv : 0 < v) (hs : s ∈ band) :
    0 < v+b*disp f s := add_pos_of_pos_of_nonneg hv (mul_nonneg hb (disp_nonneg hf hs))

theorem recip_cont (hb : 0 ≤ b) (hv : 0 < v) : ContinuousOn (recip f b v) band :=
  continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul (disp_cont hf)))
    fun _ hs => (denom_pos hf hb hv hs).ne'

theorem recip_pos (hb : 0 ≤ b) (hv : 0 < v) (hs : s ∈ band) :
    0 < recip f b v s := one_div_pos.mpr (denom_pos hf hb hv hs)

include hw

theorem avg_const (a : ℝ) : avg f w (fun _ => a) = a := by
  unfold avg total
  rw [integral_mul_const,show (∫ s in band, w s * f.j s) = f.travel w from rfl]
  exact mul_div_cancel_left₀ _ (hf.travel_pos hw).ne'

theorem avg_le (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (he : ∀ s ∈ band, F s ≤ H s) : avg f w F ≤ avg f w H :=
  div_le_div_of_nonneg_right (total_le hf hw hF hH he) (hf.travel_pos hw).le

theorem avg_lt (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (he : ∀ s ∈ band, F s < H s) : avg f w F < avg f w H := by
  have h := band_positive (((hf.travel_cont hw).mul hH).sub ((hf.travel_cont hw).mul hF))
    (fun _ hs => sub_pos.mpr (mul_lt_mul_of_pos_left (he _ hs)
      (mul_pos (hw.2.2.1 _ hs) (hf.j_pos hs))))
  simp only [Pi.sub_apply,Pi.mul_apply] at h
  rw [integral_sub (total_int hf hw hH) (total_int hf hw hF)] at h
  exact div_lt_div_of_pos_right (sub_pos.mp h) (hf.travel_pos hw)

theorem mean_anti (hb : 0 ≤ b) : StrictAntiOn (mean f w b) (Ioi (0:ℝ)) := by
  intro x hx y hy hxy
  exact avg_lt hf hw (recip_cont hf hb hy) (recip_cont hf hb hx) fun s hs =>
    one_div_lt_one_div_of_lt (denom_pos hf hb hx hs) (add_lt_add_left hxy _)

theorem mean_bounds (hb : 0 ≤ b) (hv : 0 < v) :
    mean f w b v ∈ Icc (1/(v+b*disp f sHigh)) (1/v) := by
  constructor
  · rw [← avg_const hf hw (1/(v+b*disp f sHigh))]
    exact avg_le hf hw continuousOn_const (recip_cont hf hb hv) fun _ hs =>
      one_div_le_one_div_of_le (denom_pos hf hb hv hs)
        (add_le_add_right (mul_le_mul_of_nonneg_left
          ((disp_inc hf).monotoneOn hs high_band hs.2) hb) _)
  rw [← avg_const hf hw (1/v)]
  exact avg_le hf hw (recip_cont hf hb hv) continuousOn_const fun _ hs =>
    one_div_le_one_div_of_le hv (le_add_of_nonneg_right (mul_nonneg hb (disp_nonneg hf hs)))

end TrialFlow

end PeriodicFronts
