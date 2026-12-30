module
public import Solutions.TrialCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative and uniform inverse square bound in the trial pressure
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


variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem avg_affine {F : ℝ → ℝ} (hc : ContinuousOn F band) (a b : ℝ) :
    avg f w (fun s => a*F s + b) = a*avg f w F + b := by
  rw [avg,avg,total_shift hf hw hc,add_div,mul_div_cancel_left₀ _ (hf.travel_pos hw).ne',mul_div_assoc]

theorem mean_sq (hb : 0 ≤ b) (hv : 0 < v) :
    mean f w b v ^ 2 ≤ sqMean f w b v := by
  let c := mean f w b v
  have hc := recip_cont hf hb hv
  have h : avg f w (fun s => 2*c*recip f b v s + (-(c^2))) ≤ sqMean f w b v :=
    avg_le hf hw ((continuousOn_const.mul hc).add continuousOn_const) (hc.pow 2)
      fun s _ => by linarith only [sq_nonneg (c-recip f b v s)]
  rw [avg_affine hf hw hc] at h
  change 2*c*c + -(c^2) ≤ _ at h
  change c^2 ≤ _
  linarith only [h]

theorem mean_deriv (hb : 0 ≤ b) (hv : 0 < v) :
    HasDerivAt (mean f w b) (-(sqMean f w b v)) v := by
  let F := fun x s => w s * f.j s * recip f b x s
  let D := fun x s => -(w s * f.j s * recip f b x s ^ 2)
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => w z.2 * f.j z.2) (Ioi (0:ℝ) ×ˢ band) :=
    (hf.travel_cont hw).comp continuous_snd.continuousOn fun _ hz => hz.2
  have hc : ContinuousOn (Function.uncurry D) (Ioi (0:ℝ) ×ˢ band) :=
    (h₁.mul (((constant_curve hf hw).reciprocal
      (L := fun _ => 0) (Y := fun _ => b) (R := id)
      continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hb)
        (fun _ hx => hx)).pow 2)).neg
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) (s : ℝ) (hs : s ∈ band) :
      HasDerivAt (fun y => F y s) (D x s) x := by
    simp only [F,recip,one_div]
    refine ((((hasDerivAt_id' x).add_const (b*disp f s)).inv
      (denom_pos hf hb hx hs).ne').const_mul (w s*f.j s)).congr_deriv ?_
    simp only [D,recip,one_div,inv_pow]
    ring
  have hd := Radial.average_deriv (F := F) isOpen_Ioi isCompact_Icc hv
    (fun _ hx => (hf.travel_cont hw).mul (recip_cont hf hb hx)) hc he
  refine (hd.div_const (f.travel w)).congr_deriv ?_
  unfold D sqMean avg total
  rw [integral_neg,neg_div]
  rfl

theorem inv_cont (hb : b ∈ Icc (0:ℝ) 1) :
    ContinuousOn (inverse f w b) (Ioi (0:ℝ)) :=
  (constant_curve hf hw).inv (L := fun _ => 0) (Y := fun _ => b) (P := id)
    continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hb) (fun _ h => h)

theorem slope_sq (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    p ^ 2 ≤ sqMean f w b (inverse f w b p) := by
  obtain ⟨ha,he⟩ := solve hf hw hb hp
  simpa only [he] using mean_sq hf hw hb.1 ha

def invRate (f : Shape) (w : ℝ → ℝ) (b p : ℝ) := -1 / sqMean f w b (inverse f w b p)

theorem rate_bounds (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    -1/p^2 ≤ invRate f w b p ∧ invRate f w b p < 0 := by
  have hh := slope_sq hf hw hb hp
  have h := sq_pos_of_pos hp
  rw [invRate,neg_div,neg_div]
  exact ⟨neg_le_neg (one_div_le_one_div_of_le h hh),neg_neg_of_pos (one_div_pos.mpr (h.trans_le hh))⟩

theorem inv_deriv (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    HasDerivAt (inverse f w b) (invRate f w b p) p := by
  have hs := (sq_pos_of_pos hp).trans_le (slope_sq hf hw hb hp)
  have he := (inv_cont hf hw hb).continuousAt (Ioi_mem_nhds hp)
  rw [invRate,neg_div,one_div,← inv_neg]
  refine HasDerivAt.of_local_left_inverse he (mean_deriv hf hw hb.1
    (solve hf hw hb hp).1) (neg_ne_zero.mpr hs.ne') ?_
  filter_upwards [Ioi_mem_nhds hp] with y hy
  exact (solve hf hw hb hy).2

theorem velocity_deriv (hx : x ∈ openLevels) (hp : 0 < p) :
    HasDerivAt (velocity f w x) (invRate f w (B x) p / B x) p :=
  (inv_deriv hf hw (B_mem hx) hp).div_const _

end TrialFlow

end PeriodicFronts
