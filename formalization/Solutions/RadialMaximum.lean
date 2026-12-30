module
public import Solutions.RadialRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous signed contact and the time derivative inequality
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
variable {T : ℝ} {W : Window} {A : Sample d}

theorem score_time (h : SampleLimit A W a b G) (hs : floorS d < sLow) (hw : Speed w)
    (f : Shape) (δ T t : ℝ) (hx : x ∈ radii) (hy : y ∈ radii) :
    HasDerivAt (fun z => score G f δ T (z,x,y))
      (radialRate (G t) w x - radialRate (G t) w y + δ) t := by
  have hp := ((Trajectory.radial_time h hs hw hx t).sub_const
    (radial f x)).sub_const (δ*wall x)
  have hq := ((Trajectory.radial_time h hs hw hy t).const_sub
    (radial f y)).sub_const (δ*wall y)
  exact ((hp.fun_add hq).fun_add
    (((hasDerivAt_id' t).sub_const T).const_mul δ)).congr_deriv (by ring)

theorem attain (h : SampleLimit A W a b G) (hs : floorS d < sLow) (hw : Speed w)
    (hg : ∀ t, Readout d k M (G t)) (hf : Readout d k M f)
    (hδ : 0 < δ) (hx : x ∈ levels) (hy : y ∈ levels) (T : ℝ)
    (hp : 0 < score G f δ T (T,x,y)) :
    ∃ t p q : ℝ, Peak δ (G t) f p ∧ Peak δ f (G t) q ∧
      score G f δ T (T,x,y) ≤ below δ (G t) f p + below δ f (G t) q ∧
      0 ≤ radialRate (G t) w p - radialRate (G t) w q + δ := by
  obtain ⟨c,hc,he⟩ := endpoint M hδ
  let v := max c (max x y)
  have hv : v ∈ levels := ⟨hc.1.trans (le_max_left _ _),max_lt hc.2 (max_lt hx.2 hy.2)⟩
  obtain ⟨l,hl,hi⟩ := start_low hg hf hδ T hv
  have hm : (T,x,y) ∈ box l T v := ⟨right_mem_Icc.mpr hl.le,
    ⟨hx.1,(le_max_left x y).trans (le_max_right _ _)⟩,
    ⟨hy.1,(le_max_right x y).trans (le_max_right _ _)⟩⟩
  have hk : IsCompact (box l T v) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨t,p,q⟩,⟨ht,hu,hv'⟩,hmax⟩ := hk.exists_isMaxOn ⟨_,hm⟩
    (score_cont (radial_cont (Trajectory.slope_joint h)) hf.regular δ l T hv)
  have ht' : l < t := lt_of_le_of_ne ht.1 fun e => by
    subst t
    exact (hp.trans_le (hmax hm)).not_ge (hi p hu q hv').le
  have hp' : Peak δ (G t) f p := by
    refine full_peak (hg t) hf hδ hv hu
      (fun z hz hz' => he z hz ((le_max_left _ _).trans_lt hz')) ?_
    intro z hz
    have hm' := hmax (show (t,z,q) ∈ box l T v from ⟨ht,hz,hv'⟩)
    simpa only [Set.mem_setOf_eq,score,add_le_add_iff_right] using hm'
  have hq' : Peak δ f (G t) q := by
    refine full_peak hf (hg t) hδ hv hv'
      (fun z hz hz' => he z hz ((le_max_left _ _).trans_lt hz')) ?_
    intro z hz
    have hm' := hmax (show (t,p,z) ∈ box l T v from ⟨ht,hu,hz⟩)
    simpa only [Set.mem_setOf_eq,score,add_le_add_iff_right,add_le_add_iff_left] using hm'
  refine ⟨t,p,q,hp',hq',(hmax hm).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr ht.2))),?_⟩
  refine deriv_left_sign ht' (score_time h hs hw f δ T t
    (hp'.inside (hg t).regular hf.regular hδ)
    (hq'.inside hf.regular (hg t).regular hδ)).hasDerivWithinAt ?_
  exact fun z hz =>
    hmax (show (z,p,q) ∈ box l T v from ⟨⟨hz.1,hz.2.trans ht.2⟩,hu,hv'⟩)

end Radial

end PeriodicFronts
