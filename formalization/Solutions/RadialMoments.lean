module
public import Solutions.RadialMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the moments with a moving probability measure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

variable {W : Window} {A : Sample d} {G : ℝ → Shape} {H : ℕ → ST} {U : ST} {τ δ : ℝ}

abbrev radii : Set ℝ := Ioo 0 1

theorem inc : radii ⊆ levels := Ioo_subset_Ico_self

def flux (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  total f w (fun s => 1/f.vel s y) / f.travel w

theorem flux_eq (hw : Speed w) (hf : f.Valid d) (hy : y ∈ levels) :
    flux f w y = B y * f.mean w y := by
  unfold flux total Shape.mean
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hb := B_pos (levels_open hy)
  have hv := hf.vel_pos hs hy
  change w s * f.j s * (1 / f.vel s y) = B y * (w s * f.j s * (1/(B y * f.vel s y)))
  field_simp

namespace Trajectory
variable (h : SampleLimit A W k M G) (hw : Speed w)
include h hw

theorem travel_cont : Continuous (fun t => (G t).travel w) :=
  continuousOn_univ.mp (average_cont (F := fun t s => w s * (G t).j s)
    isOpen_univ isCompact_Icc (density h hw))

theorem flux_cont (hy : y ∈ levels) :
    Continuous (fun t => flux (G t) w y) := by
  apply Continuous.div _ (travel_cont h hw) (fun t => ((h.valid t).travel_pos hw).ne')
  apply continuousOn_univ.mp
  refine average_cont (F := fun t s => w s * (G t).j s * (1/(G t).vel s y))
    isOpen_univ isCompact_Icc ?_
  have hu := time_section (F := fun t => (G t).u) (slope_joint h) (levels_open hy)
  have hvel : ContinuousOn (fun p : ℝ × ℝ => (G p.1).vel p.2 y) (plane band) :=
    (hu.comp continuous_fst).continuousOn.add (observation h).fst
  exact (density h hw).mul (continuousOn_const.div hvel fun p hp =>
    ((h.valid _).vel_pos hp.2 hy).ne')

theorem center_cont : Continuous (fun t => (G t).mean w 0) := by
  refine (flux_cont h hw zero_level).congr (fun t => ?_)
  simpa [B] using flux_eq hw (h.valid t) zero_level

theorem square_cont :
    ContinuousOn (fun p : ℝ × ℝ => meanSq (G p.1) w p.2) (plane radii) := by
  let S : Set ((ℝ × ℝ) × ℝ) := plane radii ×ˢ band
  let projTS := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)
  have hprojTS : ContinuousOn projTS S := (continuous_fst.fst.prodMk continuous_snd).continuousOn
  have hm : MapsTo projTS S (plane band) := fun p hp => ⟨mem_univ _,hp.2⟩
  have hu : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (G p.1.1).u p.1.2) S :=
    (slope_joint h).comp continuous_fst.continuousOn
      (fun _ hp => ⟨mem_univ _,levels_open (inc hp.1.2)⟩)
  have hv : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (G p.1.1).vel p.2 p.1.2) S :=
    hu.add ((observation h).fst.comp hprojTS hm)
  have hpw := average_cont (F := fun p : ℝ × ℝ => fun s =>
      w s * (G p.1).j s * powerAt (G p.1) p.2 s)
    (S := plane radii) (I := band) (isOpen_univ.prod isOpen_Ioo) isCompact_Icc
    (((density h hw).comp hprojTS hm).mul
      (continuousOn_const.div (hv.pow 2) (fun p hp =>
        (sq_pos_of_pos ((h.valid _).vel_pos hp.2 (inc hp.1.2))).ne')))
  refine (hpw.div ((travel_cont h hw).comp continuous_fst).continuousOn
    (fun p _ => ((h.valid p.1).travel_pos hw).ne')).congr ?_
  intro p hp
  change _ = total (G p.1) w (powerAt (G p.1) p.2) / (G p.1).travel w
  rw [total_power (h.valid _) hw (inc hp.2),mul_div_cancel_left₀ _
    ((h.valid _).travel_pos hw).ne']

end Trajectory

end Radial

end PeriodicFronts
