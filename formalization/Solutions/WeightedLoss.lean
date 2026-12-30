module
public import Solutions.PositionContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted maximum on an arrival interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace PositionBarrier
variable {L u ℓ a b z : ℝ} (w : PositionBarrier d L)

def weighted (ℓ ε a b : ℝ) (Y : ℝ → X d) (t z y : ℝ) :=
  (lossFactor d+ε*(t-a))*w.loss ℓ ε (b-a) (t-a) (Y t) z y

def strip (d a t : ℝ) := Icc a t ×ˢ Icc 0 (innerEdge d) ×ˢ Icc 0 (innerEdge d)

theorem weighted_cont (h : Invariant ε η K) (hs : floorS d < sLow)
    (hc : CompleteIn ε η K Y) (hab : a ≤ b) (ℓ t : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => w.weighted ℓ ε a b Y p.1 p.2.1 p.2.2) (strip d a t) := by
  have hr : Continuous Y := continuousOn_univ.mp hc.1.1
  have ht : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1-a) (strip d a t) :=
    (continuous_fst.sub continuous_const).continuousOn
  have hy : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) (strip d a t) :=
    continuous_snd.snd.continuousOn
  have h₁ := (h.relative_cont ℓ).comp ((hr.comp continuous_fst).prodMk
    continuous_snd.fst).continuousOn (s := strip d a t)
    (fun _ hp => ⟨(hc.2 _).1,inner_levels hs hp.2.1⟩)
  have h₂ := h.stateQ_cont.comp ((hr.comp continuous_fst).prodMk
    continuous_snd.snd).continuousOn (s := strip d a t)
    (fun _ hp => ⟨(hc.2 _).1,levels_open (inner_levels hs hp.2.2)⟩)
  exact (continuousOn_const.add (continuousOn_const.mul ht)).mul
    ((((hy.mul h₁).add (w.G_cont.comp_continuousOn hy)).add
      (continuousOn_const.mul (w.J_cont (sub_nonneg.mpr hab) ht hy
        (fun _ hp => sub_nonneg.mpr hp.1.1)))).sub h₂)

theorem weighted_contact (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hc : CompleteIn ε η K Y) (hab : b-a ∈ Icc 0 L)
    (ht : t ∈ Ioc a b) (hy : y ∈ levels) (hl : 0 < y) (hz : z ∈ Icc 0 (innerEdge d))
    (hr : stateSensor (Y t) - ℓ ≤ 15*(t-a)+w.r)
    (hmz : IsMaxOn (relativeLevel ℓ (Y t)) (Icc 0 (innerEdge d)) z)
    (hmy : IsLocalMax (w.loss ℓ ε (b-a) (t-a) (Y t) z) y)
    (hmt : ∀ s ∈ Icc a t, w.weighted ℓ ε a b Y s z y ≤ w.weighted ℓ ε a b Y t z y) :
    False := by
  obtain ⟨n,hn⟩ := hc.fullProfile h.visc h.relax
  have hx : t-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1.le,by linarith only [ht.2]⟩
  have hp := (hc.2 t).1
  have hz' := inner_levels hb.floor hz
  obtain ⟨hv,hw⟩ := w.loss_space hn hab.1 hx.1 (levels_open hy) hmy
  have hs := w.speed hb.floor hd he hab hx hy ((hb.rel_le h hp hz').trans hr)
    (hb.reference_pressure h hd hp hz hmz) (h.stateV_pos hp (levels_open hy)) hv hw
  have hd' := (w.loss_time hn hc.1 h.visc h.relax ht.1.le (levels_open hy)
    (levels_open hz') ℓ (b-a))
  have hh := ((((hasDerivAt_id' t).sub_const a).const_mul ε).const_add
    (lossFactor d)).fun_mul hd'
  have hh' := deriv_left_sign ht.1 hh.hasDerivWithinAt hmt
  have hε := h.visc
  have hc' := lossFactor_pos hb.floor
  have h₀ : 0 < lossFactor d+ε*(t-a) := by have := hx.1; positivity
  have h₁ := w.loss_bound h hb he hab.1 hx.1 hp hz' hy
  linarith only [hh',mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_left hs (mul_pos hε h₀).le,
    mul_pos (mul_pos hc' hε) hl,mul_nonneg (sq_nonneg ε) (mul_nonneg hx.1 hl.le)]


theorem weighted_left (h : Invariant ε η K) (hb : InteriorBand ℓ K) (hd : d ≠ 0)
    (he : w.Valid ε) (hc : CompleteIn ε η K Y) (hab : b-a ∈ Icc 0 L)
    (hr : ∀ s ∈ Icc a b, stateSensor (Y s) - ℓ ≤ 15*(s-a)+w.r)
    (ht : t ∈ Icc a b) (hz : z ∈ Icc 0 (innerEdge d)) (hy : y ∈ Icc 0 (innerEdge d))
    (hn : 0 < w.weighted ℓ ε a b Y t z y) :
    ∃ z' ∈ Icc 0 (innerEdge d), ∃ y' ∈ Icc 0 (innerEdge d),
      w.weighted ℓ ε a b Y t z y ≤ w.weighted ℓ ε a b Y a z' y' := by
  have hk : IsCompact (strip d a t) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨s,i,j⟩,⟨hs,hi,hj⟩,hm⟩ := hk.exists_isMaxOn
    ⟨(t,z,y),right_mem_Icc.mpr ht.1,hz,hy⟩
    (w.weighted_cont h hb.floor hc (sub_nonneg.mp hab.1) ℓ t)
  change s ∈ Icc a t at hs
  change i ∈ Icc 0 (innerEdge d) at hi
  change j ∈ Icc 0 (innerEdge d) at hj
  have hm' : w.weighted ℓ ε a b Y t z y ≤ w.weighted ℓ ε a b Y s i j :=
    hm (show (t,z,y) ∈ strip d a t from ⟨right_mem_Icc.mpr ht.1,hz,hy⟩)
  rcases hs.1.eq_or_lt with hh|ha
  · exact ⟨i,hi,j,hj,hh.symm ▸ hm'⟩
  have hx := sub_nonneg.mpr ha.le
  have hf := add_pos_of_pos_of_nonneg (lossFactor_pos hb.floor) (mul_nonneg h.visc.le hx)
  have hv := pos_of_mul_pos_right (hn.trans_le hm') hf.le
  change 0 < w.loss ℓ ε (b-a) (s-a) (Y s) i j at hv
  have hmax (z y : ℝ) (hz : z ∈ Icc 0 (innerEdge d)) (hy : y ∈ Icc 0 (innerEdge d)) :
      w.loss ℓ ε (b-a) (s-a) (Y s) z y ≤ w.loss ℓ ε (b-a) (s-a) (Y s) i j :=
    le_of_mul_le_mul_left (hm (show (s,z,y) ∈ strip d a t from ⟨hs,hz,hy⟩)) hf
  have hj' := inner_levels hb.floor hj
  have hl : 0 < j := by
    refine hj.1.lt_of_ne fun h0 => ?_
    have hu := w.loss_bound h hb he hab.1 hx (hc.2 s).1 (inner_levels hb.floor hi) hj'
    rw [← h0,mul_zero] at hu
    rw [← h0] at hv
    exact hv.not_ge hu
  have hmz : IsMaxOn (relativeLevel ℓ (Y s)) (Icc 0 (innerEdge d)) i := by
    intro k hk
    apply le_of_mul_le_mul_left _ hl
    have hh := hmax k j hk hj
    unfold loss at hh
    linarith only [hh]
  have hu : j < innerEdge d := by
    refine hj.2.lt_of_ne fun h0 => ?_
    rw [h0] at hv
    exact hv.not_ge (w.loss_edge h hb hd he hab.1 hx (hc.2 s).1 hi hmz)
  have hmj : IsLocalMax (w.loss ℓ ε (b-a) (s-a) (Y s) i) j := by
    filter_upwards [Icc_mem_nhds hl hu] with r hr
    exact hmax i r hi hr
  have hsb := hs.2.trans ht.2
  exact (w.weighted_contact h hb hd he hc hab ⟨ha,hsb⟩ hj' hl hi
    (hr _ ⟨ha.le,hsb⟩) hmz hmj (fun r h₁ => hm
      (show (r,i,j) ∈ strip d a t from ⟨Icc_subset_Icc_right hs.2 h₁,hi,hj⟩))).elim

end PositionBarrier
end PeriodicFronts
