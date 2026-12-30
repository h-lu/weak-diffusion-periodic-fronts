module
public import Solutions.FarComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal moments on the whole open level interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem slope_abs (hr : RegularSlope f.u) (hx : x ∈ openLevels) : f.u |x| = f.u x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,hr.even _ hx]

theorem pos (hf : f.Valid d) (hr : RegularSlope f.u) (hs : s ∈ band)
    (hx : x ∈ openLevels) : 0 < f.vel s x := by
  have he := hf.vel_pos hs (show |x| ∈ levels from ⟨abs_nonneg _,abs_lt.mpr hx⟩)
  rwa [Shape.vel,slope_abs hr hx] at he

def moment (n : ℕ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  total f w (fun s => 1 / f.vel s x ^ n) / f.travel w

theorem first (hw : Speed w) (hf : f.Valid d) (hx : x ∈ levels) :
    moment 1 f w x = B x * f.mean w x := by
  simpa only [moment,pow_one,Radial.flux] using flux_eq hw hf hx

theorem second (hw : Speed w) (hf : f.Valid d) (hx : x ∈ levels) :
    moment 2 f w x = meanSq f w x := by
  change total f w (powerAt f x) / f.travel w = _
  rw [total_power hf hw hx,mul_div_cancel_left₀ _ (hf.travel_pos hw).ne']

theorem moment_abs (n : ℕ) (w : ℝ → ℝ) (hr : RegularSlope f.u) (hx : x ∈ openLevels) :
    moment n f w |x| = moment n f w x := by
  simp only [moment,Shape.vel,slope_abs hr hx]

variable (h : SampleLimit A W k M G) (hw : Speed w)
include h hw

theorem moment_joint (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => moment n (G p.1) w p.2) (plane openLevels) := by
  let S : Set ((ℝ × ℝ) × ℝ) := plane openLevels ×ˢ band
  let proj := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)
  have hc : ContinuousOn proj S := (continuous_fst.fst.prodMk continuous_snd).continuousOn
  have hm : MapsTo proj S (plane band) := fun p hp => ⟨mem_univ _,hp.2⟩
  have hu : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (G p.1.1).u p.1.2) S :=
    (Trajectory.slope_joint h).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hv : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (G p.1.1).vel p.2 p.1.2) S :=
    hu.add ((Trajectory.observation h).fst.comp hc hm)
  have hi := average_cont (F := fun p : ℝ × ℝ => fun s =>
      w s * (G p.1).j s * (1 / (G p.1).vel s p.2 ^ n))
    (S := plane openLevels) (I := band) (isOpen_univ.prod isOpen_Ioo) isCompact_Icc
    (((Trajectory.density h hw).comp hc hm).mul
      (continuousOn_const.div (hv.pow n) (fun p hp =>
        pow_ne_zero n (pos (h.valid _) (h.readout _).regular hp.2 hp.1.2).ne')))
  exact hi.div ((Trajectory.travel_cont h hw).comp continuous_fst).continuousOn
    (fun p _ => ((h.valid p.1).travel_pos hw).ne')

theorem mean_joint :
    ContinuousOn (fun p : ℝ × ℝ => (G p.1).mean w p.2) (plane levels) := by
  have hi := (moment_joint h hw 1).mono
    (show plane levels ⊆ plane openLevels from fun _ hp => ⟨hp.1,levels_open hp.2⟩)
  refine (hi.div (B_cont.comp continuous_snd).continuousOn (fun p hp =>
    (B_pos (levels_open hp.2)).ne')).congr ?_
  intro p hp
  simp only [Pi.div_apply,Function.comp_apply]
  rw [first hw (h.valid p.1) hp.2,mul_div_cancel_left₀ _ (B_pos (levels_open hp.2)).ne']

end Moving

end PeriodicFronts
