module
public import Solutions.TrialSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removal of the double zero in the normalized response at the degenerate endpoint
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


def solvedQ (f : Shape) (w : ℝ → ℝ) (b p : ℝ) :=
  recip f b (inverse f w b p)

def tilt (f : Shape) (w : ℝ → ℝ) (b p : ℝ) :=
  avg f w fun s => disp f s * solvedQ f w b p s

def centeredQ (f : Shape) (w : ℝ → ℝ) (b p s : ℝ) :=
  (tilt f w b p - p * disp f s) * solvedQ f w b p s

def sqNorm (f : Shape) (w : ℝ → ℝ) (b p : ℝ) :=
  (sqMean f w b (inverse f w b p) * (f.travel w / width))

def signal (f : Shape) (w : ℝ → ℝ) (s : ℝ) :=
  press f w (f.z s) - press f w (f.z sLow)

def responseAt (f : Shape) (w : ℝ → ℝ) (b p : ℝ) :=
  form w (fun s => centeredQ f w b p s * signal f w s) / sqNorm f w b p

def response (f : Shape) (w : ℝ → ℝ) (p x : ℝ) := responseAt f w (B x) p

theorem avg_congr (f : Shape) (w : ℝ → ℝ) {F H : ℝ → ℝ} (he : EqOn F H band) :
    avg f w F = avg f w H := by
  unfold avg total
  exact congrArg (· / f.travel w) (setIntegral_congr_fun measurableSet_Icc
    fun _ hs => congrArg (_ * ·) (he hs))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem solvedQ_cont (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    ContinuousOn (solvedQ f w b p) band :=
  recip_cont hf hb.1 (solve hf hw hb hp).1

theorem tilt_identity (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    b * tilt f w b p = 1 - inverse f w b p * p := by
  have hv := solve hf hw hb hp
  have hc := solvedQ_cont hf hw hb hp
  have he : avg f w (fun s => b*(disp f s*solvedQ f w b p s) + 0) =
      avg f w (fun s => -(inverse f w b p)*solvedQ f w b p s + 1) := by
    apply avg_congr
    intro s hs
    have hh := denom_pos hf hb.1 hv.1 hs
    simp only [solvedQ,recip]
    field_simp
    ring
  rw [avg_affine (F := fun s => disp f s * solvedQ f w b p s) hf hw ((disp_cont hf).mul hc),avg_affine hf hw hc,add_zero] at he
  have hh : avg f w (solvedQ f w b p) = p := hv.2
  rw [hh] at he
  exact he.trans (by ring)

theorem centeredQ_identity (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) (hs : s ∈ band) :
    solvedQ f w b p s - p = b * centeredQ f w b p s := by
  have ha := tilt_identity hf hw hb hp
  rw [centeredQ,← mul_assoc,mul_sub,ha,solvedQ,recip]
  have hh := denom_pos hf hb.1 (solve hf hw hb hp).1 hs
  field_simp
  ring

theorem centeredQ_scale (hx : x ∈ openLevels) (hp : 0 < p) (hs : s ∈ band) :
    Q f w p x s - p * B x = B x ^ 2 * centeredQ f w (B x) p s := by
  rw [Q_scaled _ _ _ _ hx]
  change B x * solvedQ f w (B x) p s - p * B x = _
  rw [mul_comm p,← mul_sub,centeredQ_identity hf hw (B_mem hx) hp hs,sq,mul_assoc]

theorem sqNorm_pos (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) : 0 < sqNorm f w b p :=
  mul_pos ((sq_pos_of_pos hp).trans_le (slope_sq hf hw hb hp))
    (div_pos (hf.travel_pos hw) width_pos)

theorem response_eq (hx : x ∈ levels) (hp : 0 < p) :
    (trial d f w).response p x = response f w p x := by
  have hy := levels_open hx
  have he : form w (fun s => (Q f w p x s - p*B x)*signal f w s) =
      B x ^ 2 * form w (fun s => centeredQ f w (B x) p s * signal f w s) := by
    rw [← form_scale]
    exact form_congr w fun s hs => by rw [centeredQ_scale hf hw hy hp hs,mul_assoc]
  have hh : normSq f w p x = B x ^ 2 * sqNorm f w (B x) p := by
    rw [norm_eq hf hw hy,sqNorm]
    ring
  change form w (fun s => (Q f w p x s - p*B x)*signal f w s) / normSq f w p x = _
  rw [he,hh,mul_div_mul_left _ _ (sq_pos_of_pos (B_pos hy)).ne']
  rfl

end TrialFlow

end PeriodicFronts
