module
public import Solutions.RadialPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A compact rectangle for the two-point oscillation on the infinite past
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

open Entire (box)
variable {T : ℝ}

def score (G : ℝ → Shape) (f : Shape) (δ T : ℝ) (p : ℝ × ℝ × ℝ) :=
  below δ (G p.1) f p.2.1 + below δ f (G p.1) p.2.2 + δ*(p.1-T)

theorem score_cont
    (hc : ContinuousOn (fun p : ℝ × ℝ => radial (G p.1) p.2) (plane openLevels))
    (hr : RegularSlope f.u) (δ l T : ℝ) (hb : b ∈ levels) :
    ContinuousOn (score G f δ T) (box l T b) := by
  have hc' := hc.mono (show plane levels ⊆ plane openLevels from
    fun _ hp => ⟨hp.1,levels_open hp.2⟩)
  have hf : ContinuousOn (fun p : ℝ × ℝ => radial f p.2) (plane levels) :=
    (constant_cont hr).comp continuous_snd.continuousOn
      (fun _ hp => levels_open hp.2)
  have hw : ContinuousOn (fun p : ℝ × ℝ => δ*wall p.2) (plane levels) :=
    continuousOn_const.mul (wall_cont.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hx : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) (box l T b) (plane levels) :=
    fun _ hp => ⟨mem_univ _,hp.2.1.1,hp.2.1.2.trans_lt hb.2⟩
  have hy : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1,p.2.2)) (box l T b) (plane levels) :=
    fun _ hp => ⟨mem_univ _,hp.2.2.1,hp.2.2.2.trans_lt hb.2⟩
  exact ((((hc'.sub hf).sub hw).comp
    (continuous_fst.prodMk continuous_snd.fst).continuousOn hx).add
      (((hf.sub hc').sub hw).comp (continuous_fst.prodMk continuous_snd.snd).continuousOn hy)).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn

theorem start_low (hg : ∀ t, Readout d k M (G t)) (hf : Readout d k M f) (hδ : 0 < δ)
    (T : ℝ) (hb : b ∈ levels) :
    ∃ l < T, ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, score G f δ T (l,x,y) < 0 := by
  let C := 8*M*(1+distance b)+1
  have hp : 0 < C := by
    have hm := (hf.read _ low_band).M_pos
    have hd := distance_nonneg hb
    unfold C
    positivity
  refine ⟨T-C/δ,sub_lt_self _ (div_pos hp hδ),?_⟩
  intro x hx y hy
  have he : δ*(T-C/δ-T) = -C := by field_simp; ring
  simp only [score,he]
  unfold C
  linarith only [below_bound (hg (T-C/δ)) hf hδ hb hx,
    below_bound hf (hg (T-C/δ)) hδ hb hy]

theorem full_peak (hg : Readout d k M g) (hf : Readout d k M f) (hδ : 0 < δ)
    (hb : b ∈ levels) (hx : x ∈ Icc 0 b)
    (he : ∀ y ∈ levels, b < y → 1 ≤ distance y ∧ 12*M+δ ≤ δ*distance y)
    (hm : ∀ y ∈ Icc 0 b, below δ g f y ≤ below δ g f x) : Peak δ g f x := by
  refine ⟨⟨hx.1,hx.2.trans_lt hb.2⟩,fun y hy => ?_⟩
  rcases le_or_gt y b with ht|ht
  · exact hm y ⟨hy.1,ht⟩
  exact (outside hg hf hδ hy (he y hy ht).1 (he y hy ht).2).trans
    (hm 0 (left_mem_Icc.mpr hb.1))

end Radial

end PeriodicFronts
