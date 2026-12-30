module
public import Solutions.MovingMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rigidity and agreement of sampled pressures on the active band
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def flat (f : Shape) (w : ℝ → ℝ) : Prop :=
  ∀ s ∈ band, observed f w s = observed f w sLow

theorem realized_shift (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
    (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).r s) (shiftRate (G t) w s) t := by
  obtain ⟨_,_,_,_,_,h,he⟩ := ho.extract hl
  have hz := (h.valid t).level hs
  rw [shiftRate,observed,← (he t).2.2.2 hs,← (he t).mean w hz,← (he t).mean w zero_level]
  exact (shift_time h hl hw hs t).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (he u).symm.2.2.1 hs)

theorem spread_time (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
    (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).r s - (G u).r sLow)
      (2*(observed (G t) w sLow - observed (G t) w s)) t :=
  ((realized_shift ho hl hw hs t).fun_sub (realized_shift ho hl hw low_band t)).congr_deriv
    (by unfold shiftRate; ring)

theorem flat_clock (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w)
    (ha : ∀ t, flat (G t) w) (t : ℝ) : EqOn (G t).j (G 0).j band := by
  have he (s : ℝ) (hs : s ∈ band) : (G t).r s - (G t).r sLow =
      (G 0).r s - (G 0).r sLow := by
    have hd (u : ℝ) := spread_time ho hl hw hs u
    exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => by rw [(hd u).deriv,ha u s hs,sub_self,mul_zero]) t 0
  intro s hs
  have ht (u : ℝ) := ((ho.1 u).frozen_at hs).2.2.2.2.2.sub_const ((G u).r sLow)
  have hu := uniqueDiffOn_Icc band_order s hs
  exact ((ht t).derivWithin hu).symm.trans
    (((ht 0).congr (f₁ := fun y => (G t).r y - (G t).r sLow) he (he s hs)).derivWithin hu)

variable (hl : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f)
include hl hw hf

theorem rigid_iff_flat :
    RigidLimit d w f ↔ ∀ G, Occurs d G → ∀ t, flat (G t) w := by
  refine ⟨?_,fun ha => (rigid_iff_stationary_clock hl hw hf).mpr
    (fun _ ho => flat_clock ho hl hw (ha _ ho))⟩
  intro h G ho t s hs
  have hc (x : ℝ) (hx : x ∈ levels) : (G t).mean w x = f.mean w 0 :=
    ((h.1 G ho t).mean w hx).trans (hf.constant hl hw hx)
  exact (hc _ ((ho.1 t).level hs)).trans (hc _ ((ho.1 t).level low_band)).symm

theorem rigid_iff_gradient :
    RigidLimit d w f ↔ ∀ G, Occurs d G → ∀ t, ∀ s ∈ band,
      deriv (mirror (G t) w) ((G t).z s) = 0 := by
  constructor
  · intro h G ho t s hs
    have hc : EqOn (mirror (G t) w) (fun _ => f.mean w 0) openLevels := by
      intro x hx
      have hy : |x| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hx⟩
      exact ((h.1 G ho t).mean w hy).trans (hf.constant hl hw hy)
    exact (hc.deriv isOpen_Ioo (levels_open ((ho.1 t).level hs))).trans (deriv_const _ _)
  intro h
  apply (rigid_iff_stationary_clock hl hw hf).mpr
  intro G ho t s hs
  have hd (u : ℝ) := realized_clock ho hl hw hs u
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => by rw [(hd u).deriv,h G ho u s hs,mul_zero]) t 0

end Moving

end PeriodicFronts
