module
public import Solutions.ShiftRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous displacement response at the degenerate spatial endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def extended (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  form w (fun s => centeredQ f w (B x) p s * disp f s) / sqNorm f w (B x) p

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem extended_eq (hx : x ∈ levels) (hp : 0 < p) :
    extended f w p x = dilation f w p x := by
  have ho := levels_open hx
  have hv := velocity_pos hf hw ho hp
  have ha := action_scale hf hw hv (disp f)
  have he (s : ℝ) : recip f 1 (velocity f w x p) s = Q f w p x s := by
    rw [recip,one_mul,Q]
  rw [mean_velocity hf hw ho hp] at ha
  simp_rw [he] at ha
  have hj : form w (fun s => (Q f w p x s - p*B x)*disp f s) =
      B x ^ 2 * form w (fun s => centeredQ f w (B x) p s * disp f s) := by
    rw [← form_scale]
    exact form_congr w fun s hs => by rw [centeredQ_scale hf hw ho hp hs,mul_assoc]
  have hh : normSq f w p x = B x ^ 2 * sqNorm f w (B x) p := by
    rw [norm_eq hf hw ho,sqNorm]
    ring
  rw [dilation,← mul_div_mul_left _ _ (drop_pos hf hv).ne',← ha,hj,weight_drop hf hw hv,
    ← show f.travel w / width = time f w from rfl,velocity_norm hf hw,hh,
    mul_div_mul_left _ _ (sq_pos_of_pos (B_pos ho)).ne']
  rfl

theorem extended_cont (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => extended f w (P e) (Y e)) S := by
  have g := constant_curve hf hw
  have hb := B_cont.comp_continuousOn hY
  have hm : ∀ e ∈ S, B (Y e) ∈ Icc (0:ℝ) 1 := fun _ he => B_closed (closed_mem (hy _ he))
  have hc := g.centered (L := fun _ => 0) continuousOn_const hb hP hm hp
  have hd : ContinuousOn (fun u : E × ℝ => disp f u.2) (S ×ˢ band) :=
    (disp_cont hf).comp continuous_snd.continuousOn fun _ hu => hu.2
  have hi := g.square_cont (L := fun _ => 0) continuousOn_const hb hP hm hp
  exact (signed_cont (F := fun e s => centeredQ f w (B (Y e)) (P e) s * disp f s) hw
      (hc.mul hd)).div (hi.mul continuousOn_const)
        (fun _ he => (sqNorm_pos hf hw (hm _ he) (hp _ he)).ne')

end ShiftMode

end PeriodicFronts
