module
public import Solutions.TwinCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth matching off the locally finite set of cut times
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem smooth_factor (hc : ContinuousAt f t) (hg : ContDiffAt ℝ ∞ g (f t))
    (hd : HasDerivAt g c (f t)) (hp : 0 < c) (hh : ContDiffAt ℝ ∞ h t)
    (he : g ∘ f =ᶠ[𝓝 t] h) : ContDiffAt ℝ ∞ f t := by
  have hl := hd.hasFDerivAt_equiv hp.ne'
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hj := hg.to_localInverse hl hn
  rw [show g (f t) = h t from he.self_of_nhds] at hj
  refine (hj.comp t hh).congr_of_eventuallyEq ?_
  filter_upwards [he,hc.eventually (hg.hasStrictFDerivAt hl hn).eventually_left_inverse]
    with s hs hu
  rw [Function.comp_apply,← hs]
  exact hu.symm

theorem sensor_smooth {P : Leg d} (hp : Frame k K ε η P)
    (he : ContDiff ℝ ∞ (electric P.Y)) (hη : 0 < η) : ContDiff ℝ ∞ (sensor P.Y) := by
  have hr : ContDiff ℝ ∞ R := by
    unfold R
    exact (contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))).sub
      (contDiff_const.mul ((contDiff_id.add contDiff_const).pow 3))
  have hd : ContDiff ℝ ∞ (deriv (electric P.Y)) := (contDiff_infty_iff_deriv.mp he).2
  have hh : sensor P.Y = fun t => R (electric P.Y t) - η/beta * deriv (electric P.Y) t := by
    ext t
    rw [(hp.electric_deriv t).deriv,beta]
    field_simp
    <;> ring
  rw [hh]
  exact (hr.comp he).sub (contDiff_const.mul hd)

theorem phase_smooth {P : Leg d} (hp : Frame k K ε η P)
    (he : ContDiff ℝ ∞ (electric P.Y)) (hη : 0 < η) (i a : ℝ) :
    ContDiff ℝ ∞ ((arc i P).phase a) :=
  ((contDiff_const.mul ((sensor_smooth hp he hη).sub contDiff_const)).sub
    contDiff_const).div_const _

theorem field_smooth_arc {P : Leg d} (he : ContDiff ℝ ∞ (electric P.Y)) (i : ℝ) :
    ContDiff ℝ ∞ (arc i P).x :=
  contDiff_const.mul (he.add contDiff_const)

theorem Good.smooth (h₀ : H.Good W V k K ε η) (ht : H.regular t) : ContDiffAt ℝ ∞ H.f t := by
  obtain ⟨n,ht,hu⟩ := ht
  have hp := h₀.pair n
  have h₁ : ContDiff ℝ ∞ (electric (H.P.leg n).Y) :=
    h₀.fst.alt.2.1.1.electric_smooth h₀.visc h₀.relax
  have h₂ : ContDiff ℝ ∞ (electric (H.Q.leg n).Y) :=
    h₀.snd.alt.2.1.1.electric_smooth h₀.visc h₀.relax
  rcases lt_or_gt_of_ne hu with hl|hl
  · have hi : t ∈ Ioo (H.left n).start (H.a n) := ⟨ht.1,hl⟩
    refine smooth_factor h₀.continuous.continuousAt
      (phase_smooth (h₀.frame₂ n) h₂ h₀.relax (side n) (H.e n)).contDiffAt
      (hp.snd.dphase _) (hp.snd.phase_pos (hp.before (Ioo_subset_Icc_self hi)))
      (phase_smooth (h₀.frame₁ n) h₁ h₀.relax (side n) (H.a n)).contDiffAt ?_
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
    exact hp.phase s hs
  have hi : t ∈ Ioo (H.a n) (H.left n).stop := ⟨hl,ht.2⟩
  refine smooth_factor h₀.continuous.continuousAt
    (field_smooth_arc (P := H.Q.leg n) h₂ (side n)).contDiffAt
    (hp.snd.dx _) (div_pos (hp.snd.h_pos (hp.after (Ioo_subset_Icc_self hi)))
      (mul_pos (by norm_num) h₀.relax))
    (field_smooth_arc (P := H.P.leg n) h₁ (side n)).contDiffAt ?_
  filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
  exact hp.field s hs

end Coupling

end Twin

end PeriodicFronts
