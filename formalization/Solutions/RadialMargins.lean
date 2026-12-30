module
public import Solutions.RadialLocalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform travel time and first moments measured from the two ends of the band
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

def used (g : Shape) (s : ℝ) := g.r s - g.r sLow

theorem span_low (hg : g.Valid d) : Cubic.width ≤ span g :=
  (hg.shift_bounds low_band high_band).2.trans
    (mul_le_of_le_one_left (span_pos hg).le (B_le_one _))

theorem duration_bound (hg : Readout d k M g) (hw : Speed w) : g.travel w ≤ M := by
  have hu : span g ≤ M := by
    unfold span
    linarith only [(hg.read _ high_band).radius.2,(hg.read _ low_band).radius.1]
  refine le_trans ?_ hu
  rw [← jac_total hg.valid,Shape.travel]
  refine setIntegral_mono_on (hg.valid.travel_integrable hw)
    (hg.valid.j_cont.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc ?_
  intro s hs
  obtain ⟨t,ht,rfl⟩ := at_level hs
  exact mul_le_of_le_one_left (hg.valid.j_pos hs).le (speed_bounds hw ht).2

theorem used_cont (hg : g.Valid d) : ContinuousOn (used g) band :=
  hg.r_cont.sub continuousOn_const

theorem used_integral (hg : g.Valid d) :
    (∫ s in band, g.j s * used g s) = (span g)^2 / 2 := by
  have he := band_primitive (F := fun s => (used g s)^2/2)
    (G := fun s => g.j s * used g s)
    (((used_cont hg).pow 2).div_const 2) (hg.j_cont.mul (used_cont hg)) (by
      intro s hs
      refine ((((hg.shift_rate hs).sub_const (g.r sLow)).fun_pow 2).div_const 2).congr_deriv ?_
      unfold used
      ring)
  rw [he]
  simp only [used,span,sub_self]
  ring

theorem first_moment (hg : g.Valid d) (hw : Speed w) {F : ℝ → ℝ}
    (hc : ContinuousOn F band) (hn : ∀ s ∈ band, 0 ≤ F s)
    (he : (∫ s in band, g.j s * F s) = (span g)^2 / 2) :
    Cubic.width^2/4 ≤ total g w F := by
  obtain ⟨c,hh⟩ := exists_cut hw
  refine le_trans ?_ (total_floor hg hh hc hn)
  rw [he]
  have ha : 1/2 ≤ W w c := by linarith only [hh.positive]
  have hb := pow_le_pow_left₀ Cubic.width_pos.le (span_low hg) 2
  linarith only [hb,mul_le_mul_of_nonneg_right ha (sq_nonneg (span g))]

theorem used_total (hg : g.Valid d) (hw : Speed w) :
    Cubic.width^2/4 ≤ total g w (used g) :=
  first_moment hg hw (used_cont hg)
    (fun _ hs => sub_nonneg.mpr (hg.r_strict.monotoneOn low_band hs hs.1)) (used_integral hg)

theorem rest_total (hg : g.Valid d) (hw : Speed w) :
    Cubic.width^2/4 ≤ total g w (rest g) :=
  first_moment hg hw (rest_cont hg)
    (fun _ hs => sub_nonneg.mpr (hg.r_strict.monotoneOn hs high_band hs.2)) (rest_integral hg)

end Radial

end PeriodicFronts
