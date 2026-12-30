module
public import Solutions.JointRegularity
public import Solutions.Compactness
public import ProofInterfaces.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity and flux balances on a complete rigid trajectory
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η s t : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)}

theorem ClassicalOn.earlier (h : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η)
    (hs : s < t) : evolveD hε hη (base (Y s)) (t-s) = base (Y t) := by
  rw [← evolveX_base hε hη _ (sub_pos.mpr hs),evolveX_complete hε hη h s
    (sub_nonneg.mpr hs.le),add_sub_cancel]

theorem ClassicalDensity.earlier (hn : ClassicalDensity ε univ Y n) (h : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (hs : s < t) :
    n t = evolveN hε hη (base (Y s)) (t-s) := by
  have hv := hn.2.2.2.2 t (mem_univ _)
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hv.2.1.continuous
    (evolveN_smooth hε hη _ (sub_pos.mpr hs)).continuous
  exact hv.1.trans (by rw [← h.earlier hε hη hs]; exact (evolveN_ae hε hη _ (sub_pos.mpr hs)).symm)

theorem ClassicalDensity.smooth (hn : ClassicalDensity ε univ Y n) (h : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) : ContDiff ℝ ∞ (Function.uncurry n) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  obtain ⟨s,hs⟩ := exists_lt z.1
  let g (w : ℝ × ℝ) := (w.1-s,w.2)
  have hg : ContDiffAt ℝ ∞ g z :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  have hm : forwardStrip ∈ 𝓝 (g z) :=
    prod_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hs)) univ_mem
  have hc := (evolveN_joint hε hη (base (Y s))).contDiffAt hm
  refine (hc.comp z hg).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds hs) univ_mem] with p hp
  exact congrFun (hn.earlier h hε hη hp.1) p.2

theorem ClassicalOn.electric_smooth (h : ClassicalOn ε η univ Y) (hε : 0 < ε) (hη : 0 < η) :
    ContDiff ℝ ∞ (electric Y) := by
  refine contDiff_iff_contDiffAt.mpr fun r => ?_
  obtain ⟨s,hs⟩ := exists_lt r
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => t-s) r := contDiffAt_id.sub contDiffAt_const
  have hc := (field_smooth hε hη (base (Y s))).contDiffAt (Ioi_mem_nhds (sub_pos.mpr hs))
  refine (hc.comp r hg).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with a ha
  exact congrArg field (h.earlier hε hη ha).symm

structure FullProfile (ε : ℝ) (Y : ℝ → X d) (n : ST) : Prop where
  classical : ClassicalDensity ε univ Y n
  smooth : ContDiff ℝ ∞ (Function.uncurry n)
  symm : ∀ t z, n t (d-z) = 1-n t (d+z)
  pos : ∀ t x, 0 < deriv (n t) x
  concave : ∀ t z, 0 < z → deriv (deriv (n t)) (d+z) ≤ 0
  interior : ∀ t x, 0 < n t x ∧ n t x < 1

theorem Plan.CompleteIn.fullProfile (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η) :
    ∃ n, FullProfile ε Y n := by
  obtain ⟨n,hn⟩ := h.1.2.2.2
  have hh (t : ℝ) : (∀ z, n t (d-z) = 1-n t (d+z)) ∧
      (∀ x, 0 < deriv (n t) x) ∧ ∀ z, 0 < z → deriv (deriv (n t)) (d+z) ≤ 0 := by
    obtain ⟨g,hg,hc,hs,hp,hd⟩ := (h.2 t).2
    have hv := hn.2.2.2.2 t (mem_univ _)
    rw [Measure.eq_of_ae_eq (hv.1.trans hg.symm) hv.2.1.continuous hc.continuous]
    exact ⟨hs,hp,hd⟩
  refine ⟨n,hn,hn.smooth h.1 hε hη,fun t => (hh t).1,fun t => (hh t).2.1,
    fun t => (hh t).2.2,?_⟩
  intro t
  obtain ⟨s,hs⟩ := exists_lt t
  rw [hn.earlier h.1 hε hη hs]
  exact evolveN_strict hε hη _ (sub_pos.mpr hs)

namespace FullProfile

theorem version (h : FullProfile ε Y n) (t : ℝ) :
    n t =ᵐ[volume] density (base (Y t)) := (h.classical.2.2.2.2 _ (mem_univ t)).1

theorem space (h : FullProfile ε Y n) (t : ℝ) : ContDiff ℝ ∞ (n t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem ends (h : FullProfile ε Y n) (t : ℝ) :
    Tendsto (n t) atBot (𝓝 0) ∧ Tendsto (n t) atTop (𝓝 1) :=
  ⟨(h.classical.2.2.2.2 _ (mem_univ t)).2.2.1,(h.classical.2.2.2.2 _ (mem_univ t)).2.2.2.1⟩

theorem inc (h : FullProfile ε Y n) (t : ℝ) : StrictMono (n t) :=
  strictMono_of_deriv_pos (h.pos t)

theorem half (h : FullProfile ε Y n) (t : ℝ) : n t d = 1/2 := by
  have hs := h.symm t 0
  rw [add_zero,sub_zero] at hs
  linarith

theorem time (h : FullProfile ε Y n) (t x : ℝ) :
    HasDerivAt (fun r => n r x) (F (electric Y t) * ((1-2*n t x)*deriv (n t) x) +
      ε * deriv (deriv (n t)) x) t :=
  ((h.classical.2.2.2.2 _ (mem_univ t)).2.2.2.2 x).2


theorem sensor_deriv (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (sensor Y) (4*F (electric Y t) * n t 0 * (1-n t 0) +
      4*ε * deriv (n t) 0) t := by
  obtain ⟨s,hs⟩ := exists_lt t
  have hd := observation_deriv hε hη (base (Y s)) (sub_pos.mpr hs)
  have he := hc.earlier hε hη hs
  change HasDerivAt _ (4*F (field (base (Y t))) * _ * _ + _) _
  rw [h.classical.earlier hc hε hη hs,← he]
  refine (hd.comp_sub_const t s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact congrArg observe (hc.earlier hε hη hr).symm

theorem centre_deriv (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (centredMass (base ∘ Y) n)
      (F (electric Y t) + 4*ε*deriv (n t) d) t := by
  obtain ⟨s,hs⟩ := exists_lt t
  have hu := evolveN_hasProfile hε hη (base (Y s))
  have hd := hu.centre_deriv (evolveN_regular hε hη _) (sub_pos.mpr hs)
    (by rw [← h.classical.earlier hc hε hη hs,h.half])
  rw [coeff,spatialD,hc.earlier hε hη hs,← h.classical.earlier hc hε hη hs] at hd
  refine (hd.comp_sub_const t s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  dsimp only [Function.comp_apply,centredMass]
  rw [hc.earlier hε hη hr,← h.classical.earlier hc hε hη hr]

end FullProfile
end PeriodicFronts
