module
public import Solutions.Precompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity of a scalar companion under variations of the physical solution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η M T t : ℝ} {p q : D d} {Z W : ℝ → D d}

theorem HeatSegment.first_eq {p : Ambient} {Q : ℝ → Ambient} (h : HeatSegment ε p Q T)
    (ht : t ∈ Icc 0 T) : (Q t).fst = (advance ε 1 p Q t).fst := by
  change (Q t).fst = refExcess + _
  rw [← h.2 t ht,add_sub_cancel]

theorem heat_segment_dist (hε : 0 < ε) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q p : Ambient) (Q P : ℝ → Ambient) (K : ℝ),
      HeatSegment ε q Q T → HeatSegment ε p P T →
      (∀ r ∈ Icc 0 T, ‖Q r‖ ≤ M) → (∀ r ∈ Icc 0 T, ‖P r‖ ≤ M) →
      (∀ r ∈ Icc 0 T, |(Q r).snd - (P r).snd| ≤ K) →
      ∀ t ∈ Icc 0 T, dist (Q t) (P t) ≤ 2 * (dist q p + K) * exp (B*t) := by
  obtain ⟨B,hB,hb⟩ := lossKernel_small hε one_pos hM hT
  refine ⟨B,hB,?_⟩
  intro q p Q P K hQ hP hq hp hk
  refine exp_control hT hB.le (fun r hr => (hQ.1 r hr).tendsto.dist (hP.1 r hr))
    (fun _ _ => dist_nonneg) ?_
  intro A hA ha t ht
  have hs := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have he := advance_dist hε one_pos ht.1 (hQ.mono ht.2).1 (hP.mono ht.2).1
    (fun r hr => hq r (hs hr)) (fun r hr => hp r (hs hr))
    hB.le hA (hb t ht) (fun r hr => ha r (hs hr)) q p
  rw [ambient_dist,← hQ.first_eq ht,← hP.first_eq ht] at he
  rw [ambient_dist]
  have hfst := le_trans (le_add_of_nonneg_right (abs_nonneg _)) he
  linarith only [hfst,hk t ht,show 0 ≤ A * exp (B*t) by positivity]

def Companion (hε : 0 < ε) (hη : 0 < η) (q : D d) (Z : ℝ → D d) : Prop :=
  Prescribed ε (fun t => field (evolveD hε hη q t)) Z

variable {hε : 0 < ε} {hη : 0 < η}

theorem Companion.bounded (h : Companion hε hη q Z) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ici (0:ℝ), |field (Z t)| ≤ L ∧ observe (Z t) ≤ L := by
  obtain ⟨M,hM,hm⟩ := evolveD_bounded hε hη q
  exact (evolveD_mild hε hη q).prescribed.transfer_bound h hε hM hm

theorem Companion.norm_bounded (h : Companion hε hη q Z) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ici (0:ℝ), ‖(Z t).val‖ ≤ L := by
  obtain ⟨M,hM,hm⟩ := h.bounded
  refine ⟨2*M+|d|,by positivity,?_⟩
  intro t ht
  rw [ambient_norm,norm_excess]
  change observe (Z t) / 2 + d + |field (Z t)| ≤ _
  linarith only [hM,(hm t ht).1,(hm t ht).2,le_abs_self d]

theorem Companion.precompact (h : Companion hε hη q Z) (ht : 0 < t) :
    IsCompact (closure (Z '' Ici t)) := by
  obtain ⟨M,hM,hm⟩ := h.bounded
  exact Plan.Prescribed.precompact h hε hM hm ht

theorem Companion.shifts (h : Companion hε hη q Z) (ht : 0 ≤ t) :
    Companion hε hη (evolveD hε hη q t) (fun r => Z (t+r)) := by
  have h' := Plan.Prescribed.restart h hε ht
  exact ⟨h'.1,fun r hr => (h'.2.1 r hr).trans (congrArg field
    (evolveD_add hε hη q ht hr)),h'.2.2⟩


theorem Companion.evolve (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    Companion hε hη q (evolveD hε hη q) := (evolveD_mild hε hη q).prescribed

theorem Companion.tendsto {a : ℕ → ℝ} {w : D d}
    (hz : Companion hε hη q Z) (hw : Companion hε hη p W) (hw₀ : W 0 = w)
    (ha : Tendsto a atTop atTop)
    (he : Tendsto (fun n => evolveD hε hη q (a n)) atTop (𝓝 p))
    (hg : Tendsto (fun n => Z (a n)) atTop (𝓝 w)) (hT : 0 ≤ T) :
    Tendsto (fun n => Z (a n + T)) atTop (𝓝 (W T)) := by
  obtain ⟨M,hM,hm⟩ := (evolve hε hη q).norm_bounded
  obtain ⟨C,_,hc⟩ := segment_uniform_lip hε hη hT
    (show 0 ≤ M + ‖p.val‖ by positivity)
  obtain ⟨L,hL,hl⟩ := hz.norm_bounded
  obtain ⟨N,hN,hn⟩ := hw.norm_bounded
  obtain ⟨B,_,hb⟩ := heat_segment_dist hε hT (show 0 ≤ L+N by positivity)
  have h₁ := tendsto_iff_dist_tendsto_zero.mp he
  have h₂ := tendsto_iff_dist_tendsto_zero.mp hg
  have hlim := ((h₂.add (h₁.const_mul C)).const_mul 2).mul_const (exp (B*T))
  rw [mul_zero,add_zero,mul_zero,zero_mul] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [ha.eventually (eventually_ge_atTop 0)] with i hi
  have hy := (mild_iff_segments hε hη _ _).mp (evolveD_mild hε hη (evolveD hε hη q (a i))) T hT
  have hp := (mild_iff_segments hε hη _ _).mp (evolveD_mild hε hη p) T hT
  have hj := hc _ _ _ _ hy hp ((hm _ hi).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left hM.le)
  have hr := Plan.Prescribed.segment (hz.shifts hi) hε hT
  have hs := Plan.Prescribed.segment hw hε hT
  rw [hw₀] at hs
  rw [add_zero] at hr
  refine hb _ _ _ _ _ hr hs
    (fun r h => (hl (a i+r) (add_nonneg hi h.1)).trans (le_add_of_nonneg_right hN.le))
    (fun r h => (hn _ h.1).trans (le_add_of_nonneg_left hL.le)) ?_ _ (right_mem_Icc.mpr hT)
  intro r h
  change |field (Z (a i+r)) - field (W r)| ≤ _
  rw [(hz.shifts hi).2.1 _ h.1,hw.2.1 _ h.1]
  exact (field_dist_le _ _).trans (hj _ h)


theorem Companion.gap_limit (h : Companion hε hη q Z) :
    ∃ ℓ : ℝ, Tendsto (fun r => dist (evolveD hε hη q r) (Z r)) atTop (𝓝 ℓ) := by
  let f (r : ℝ) := dist (evolveD hε hη q (max 0 r)) (Z (max 0 r))
  have hm : Antitone f := by
    intro a b hab
    rcases (max_le_max (le_refl (0:ℝ)) hab).eq_or_lt with he|he
    · simp only [f,he,le_refl]
    exact ((evolveD_mild hε hη q).prescribed.contraction h hε (le_max_left _ _) he).1
  refine ⟨_,(tendsto_atTop_ciInf hm ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  simp only [f,max_eq_right hr]

theorem Companion.synchronizes (h : Companion hε hη q Z) :
    Tendsto (fun r => dist (evolveD hε hη q r) (Z r)) atTop (𝓝 0) := by
  obtain ⟨ℓ,hℓ⟩ := h.gap_limit
  let Y := evolveD hε hη q
  have hc := (evolveD_precompact hε hη q one_pos).prod (h.precompact one_pos)
  let u (i : ℕ) := (Y (i+1),Z (i+1))
  have hi (n : ℕ) : (n:ℝ)+1 ∈ Ici (1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨⟨p,w⟩,_,φ,hφ,hc'⟩ := hc.tendsto_subseq (x := u) fun i =>
    ⟨subset_closure (mem_image_of_mem _ (hi i)),subset_closure (mem_image_of_mem _ (hi i))⟩
  let a (i : ℕ) : ℝ := (φ i:ℝ) + 1
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hp : Tendsto (fun i => Y (a i)) atTop (𝓝 p) :=
    (continuous_fst.tendsto _).comp hc'
  have hw : Tendsto (fun i => Z (a i)) atTop (𝓝 w) :=
    (continuous_snd.tendsto _).comp hc'
  have he : field w = field p := by
    refine tendsto_nhds_unique ((continuous_field _).continuousAt.tendsto.comp hw)
      (((continuous_field _).continuousAt.tendsto.comp hp).congr fun i => ?_)
    exact (h.2.1 _ (zero_le_one.trans (hi (φ i)))).symm
  have hv := (evolveD_mild hε hη p).prescribed
  obtain ⟨W,hW,h₀⟩ := prescribed_exists hε hv.field_cont w (by rwa [evolveD_zero])
  have hp' : Tendsto (fun i => Y (a i+1)) atTop (𝓝 (evolveD hε hη p 1)) := by
    refine (((evolveD_cont_data hε hη zero_le_one).tendsto p).comp hp).congr fun i => ?_
    exact (evolveD_add hε hη q (zero_le_one.trans (hi (φ i))) zero_le_one).symm
  have hw' := h.tendsto hW h₀ ha hp hw zero_le_one
  have h₁ := tendsto_nhds_unique (hp.dist hw) (hℓ.comp ha)
  have h₂ := tendsto_nhds_unique (hp'.dist hw') (hℓ.comp (tendsto_atTop_add_const_right _ 1 ha))
  have hstrict := (hv.contraction hW hε (le_refl 0) one_pos).2
  rw [evolveD_zero,h₀,h₁,h₂] at hstrict
  have hsame : p = w := by_contra fun hne => (lt_irrefl _) (hstrict hne)
  rwa [← h₁,hsame,dist_self] at hℓ

end PeriodicFronts
