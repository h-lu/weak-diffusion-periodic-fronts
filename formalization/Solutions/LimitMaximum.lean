module
public import Solutions.LimitContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attainment of the two-point maximum on the infinite past
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Entire
variable {d k K M s t x y δ a b c l r : ℝ} {f g : Shape} {G H : ℝ → Shape} {w : ℝ → ℝ}

open Green

def score (G H : ℝ → Shape) (δ T : ℝ) (p : ℝ × ℝ × ℝ) :=
  below δ (G p.1) (H p.1) p.2.1 + below δ (H p.1) (G p.1) p.2.2 + δ*(p.1-T)

def box (l T b : ℝ) : Set (ℝ × ℝ × ℝ) := Icc l T ×ˢ Icc 0 b ×ˢ Icc 0 b

variable {u v T : ℝ}

theorem score_cont (h : Bounds d k M G) (h' : Bounds d u v H)
    (hw : Speed w) (ha : Averaged w G) (ha' : Averaged w H) (δ l T : ℝ)
    (hb : b ∈ levels) : ContinuousOn (score G H δ T) (box l T b) := by
  have hx : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) (box l T b) (univ ×ˢ levels) :=
    fun _ hp => ⟨mem_univ _,hp.2.1.1,hp.2.1.2.trans_lt hb.2⟩
  have hy : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1,p.2.2)) (box l T b) (univ ×ˢ levels) :=
    fun _ hp => ⟨mem_univ _,hp.2.2.1,hp.2.2.2.trans_lt hb.2⟩
  exact (((below_cont h h' hw ha ha' δ).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn hx).add
    ((below_cont h' h hw ha' ha δ).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn hy)).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn

theorem below_bound (h : Bounds d k M G) (h' : Bounds d u v H)
    (hδ : 0 < δ) (hb : b ∈ levels) (t : ℝ) (hx : x ∈ Icc 0 b) :
    below δ (G t) (H t) x ≤ 12*(M+v)*size b := by
  have hx' : x ∈ levels := ⟨hx.1,hx.2.trans_lt hb.2⟩
  have hi : size x ≤ size b := rpow_le_rpow_of_nonpos (sub_pos.mpr hb.2)
    (sub_le_sub_left hx.2 _) (by norm_num)
  have hu := (le_abs_self _).trans ((abs_sub ((G t).M x) ((H t).M x)).trans
    (add_le_add (h.growth t x hx') (h'.growth t x hx')))
  unfold below
  linarith only [hu,div_pos hδ (arcWeight_pos (levels_open hx')),
    mul_le_mul_of_nonneg_left hi (add_pos h.upper h'.upper).le]

theorem start_low (h : Bounds d k M G) (h' : Bounds d u v H) (hδ : 0 < δ)
    (T : ℝ) (hb : b ∈ levels) :
    ∃ l < T, ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, score G H δ T (l,x,y) < 0 := by
  let C := 24*(M+v)*size b+1
  have hp : 0 < C := by
    have hu := add_pos h.upper h'.upper
    have hh := size_pos hb
    unfold C
    positivity
  refine ⟨T-C/δ,sub_lt_self _ (div_pos hp hδ),?_⟩
  intro x hx y hy
  have he : δ * (T-C/δ-T) = -C := by field_simp; ring
  simp only [score]
  rw [he]
  have h₁ := below_bound h h' hδ hb (T-C/δ) hx
  have h₂ := below_bound h' h hδ hb (T-C/δ) hy
  dsimp only [C] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem attain (h : Bounds d k M G) (h' : Bounds d u v H)
    (hw : Speed w) (ha : Averaged w G) (ha' : Averaged w H)
    (hδ : 0 < δ) (hx : x ∈ levels) (hy : y ∈ levels) (T : ℝ)
    (hs : 0 < score G H δ T (T,x,y)) :
    ∃ t p q : ℝ, Peak δ (G t) (H t) p ∧ Peak δ (H t) (G t) q ∧
      score G H δ T (T,x,y) ≤ below δ (G t) (H t) p + below δ (H t) (G t) q ∧
      0 ≤ 2*((G t).mean w p-(H t).mean w p)
        + 2*((H t).mean w q-(G t).mean w q) + δ := by
  obtain ⟨c,hc,he⟩ := endpoint h h' hδ
  let b := max c (max x y)
  have hb : b ∈ levels := ⟨hc.1.trans (le_max_left _ _),max_lt hc.2 (max_lt hx.2 hy.2)⟩
  obtain ⟨l,hl,hi⟩ := start_low h h' hδ T hb
  have hm : (T,x,y) ∈ box l T b := ⟨right_mem_Icc.mpr hl.le,
    ⟨hx.1,(le_max_left x y).trans (le_max_right _ _)⟩,
    ⟨hy.1,(le_max_right x y).trans (le_max_right _ _)⟩⟩
  have hk : IsCompact (box l T b) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨t,p,q⟩,⟨ht,hp,hq⟩,hmax⟩ :=
    hk.exists_isMaxOn ⟨_,hm⟩ (score_cont h h' hw ha ha' δ l T hb)
  have ht' : l < t := lt_of_le_of_ne ht.1 fun e => by
    subst t
    exact (hs.trans_le (hmax hm)).not_ge (hi p hp q hq).le
  have hp' : p ∈ levels := ⟨hp.1,hp.2.trans_lt hb.2⟩
  have hq' : q ∈ levels := ⟨hq.1,hq.2.trans_lt hb.2⟩
  have z0 : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.1
  refine ⟨t,p,q,⟨hp',?_⟩,⟨hq',?_⟩,(hmax hm).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr ht.2))),?_⟩
  · have hu (z : ℝ) (hz : z ∈ Icc 0 b) : below δ (G t) (H t) z ≤ below δ (G t) (H t) p := by
      have hs' : score G H δ T (t,z,q) ≤ score G H δ T (t,p,q) := hmax (show (t,z,q) ∈ box l T b from ⟨ht,hz,hq⟩)
      simp only [score,add_le_add_iff_right] at hs'
      exact hs'
    intro z hz
    rcases le_or_gt z b with hz'|hz'
    · exact hu z ⟨hz.1,hz'⟩
    exact (he t z hz ((le_max_left _ _).trans_lt hz')).1.trans
      ((below_zero _ _ _).symm.le.trans (hu _ z0))
  · have hu (z : ℝ) (hz : z ∈ Icc 0 b) : below δ (H t) (G t) z ≤ below δ (H t) (G t) q := by
      have hs' : score G H δ T (t,p,z) ≤ score G H δ T (t,p,q) := hmax (show (t,p,z) ∈ box l T b from ⟨ht,hp,hz⟩)
      simp only [score,add_le_add_iff_right,add_le_add_iff_left] at hs'
      exact hs'
    intro z hz
    rcases le_or_gt z b with hz'|hz'
    · exact hu z ⟨hz.1,hz'⟩
    exact (he t z hz ((le_max_left _ _).trans_lt hz')).2.trans
      ((below_zero _ _ _).symm.le.trans (hu _ z0))
  apply deriv_left_sign (f := fun z => score G H δ T (z,p,q)) ht'
  · refine HasDerivAt.hasDerivWithinAt ?_
    exact (((below_time ha ha' δ t hp').fun_add (below_time ha' ha δ t hq')).fun_add
      (((hasDerivAt_id' t).sub_const T).const_mul δ)).congr_deriv (by ring)
  intro z hz
  exact hmax (show (z,p,q) ∈ box l T b from ⟨⟨hz.1,hz.2.trans ht.2⟩,hp,hq⟩)

end Entire

end PeriodicFronts
