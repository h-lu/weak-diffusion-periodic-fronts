module
public import Solutions.ReturnTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The section return has compact closure inside the section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {M C r v : ℝ}

theorem Launch.trip_pos (h : Launch ε η d C r) : 0 < tripBound d C r :=
  mul_pos (by norm_num) (add_pos h.duration_pos one_pos)

theorem Launch.section_above (h : Launch ε η d C r) : floorS d < sHigh-20*r := by
  linarith only [h.margin,h.size.pos,band_width]

variable (hε : 0 < ε) (hη : 0 < η)
include hε hη

theorem return_self (hl : Launch ε η d C r) (hv : 0 < v) :
    ∃ M, v ≤ M ∧ MapsTo (returnMap hε hη r)
      (leftSection d M C (20*r)) (leftSection d M C (20*r)) := by
  obtain ⟨L,hL,hs⟩ := short_slope hε hl.trip_pos (by norm_num : (0:ℝ)≤14)
  let M := max v (L / √(1/40))
  have hm : 0 < M := hv.trans_le (le_max_left _ _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro p hp
  change SectionData M C (20*r) p at hp
  obtain ⟨ht,hb,_,hc⟩ := hp.times hε hη hl
  let τ := (tripTimes hε hη r p).2
  have hτ : 0 < τ := ht.pos
  have h := hp.outgoing hε hη hl
  have hf := h.front τ
  refine show SectionData M C (20*r) (evolveD hε hη p τ) from
    ⟨hf,ht.end_eq,ht.end_close,(hf.cap_iff hm).mpr ?_,h.wall hτ.le⟩
  have hy := h.mild.prescribed
  have ha (t : ℝ) (ht : t ∈ Ioc 0 (tripBound d C r)) :
      |coeff (evolveD hε hη p) t| ≤ 14 := by
    rw [coeff,F,abs_le]
    constructor <;> linarith only [h.field_lower ht.1.le,h.field_upper ht.1.le]
  have hh := hs _ _ hy.coeff_cont ha (hy.regular hε) (fun _ hz => hy.bounds hε hz)
    (hy.restarts hε) τ ⟨hτ,hc⟩ d
  have ht' : 1/40 ≤ τ := hb.trans ht.left.later.le
  rw [h.N_scalar hτ]
  exact (le_abs_self _).trans (hh.trans ((div_le_div_of_nonneg_left hL
    (by positivity : 0 < √((1:ℝ)/40)) (sqrt_le_sqrt ht')).trans (le_max_right _ _)))

theorem return_closure (hl : Launch ε η d C r) (hM : 0 < M)
    (hm : MapsTo (returnMap hε hη r) (leftSection d M C (20*r)) (leftSection d M C (20*r))) :
    closure (returnMap hε hη r '' leftSection d M C (20*r)) ⊆ leftSection d M C (20*r) := by
  intro q hq
  refine section_closed_at_front hM ?_ (closure_mono hm.image_subset hq)
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hq
  choose w hw he using hu
  let τ := fun i => (tripTimes hε hη r (w i)).2
  have ht (i : ℕ) : τ i ∈ Icc (1/40) (tripBound d C r) := by
    obtain ⟨hh,hb,_,hc⟩ := SectionData.times hε hη (hw i) hl
    exact ⟨hb.trans hh.left.later.le,hc⟩
  have hk := (section_compact d C (20*r) hM).prod
    (isCompact_Icc (a := (1:ℝ)/40) (b := tripBound d C r))
  obtain ⟨⟨p,t⟩,⟨hp,ht'⟩,φ,hφ,hs⟩ := hk.tendsto_subseq (x := fun i => (w i,τ i))
    (fun i => ⟨subset_closure (hw i),ht i⟩)
  have h₀ : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/40) ht'.1
  have hv : Tendsto (fun i => evolveD hε hη (w (φ i)) (τ (φ i))) atTop
      (𝓝 (evolveD hε hη p t)) :=
    evolveD_tendsto hε hη h₀ ((continuous_fst.tendsto _).comp hs)
      ((continuous_snd.tendsto _).comp hs)
  have hz := tendsto_nhds_unique (hu'.comp hφ.tendsto_atTop)
    (hv.congr fun i => he (φ i))
  rw [hz]
  exact closure_shape hε hη (closure_mono (fun _ ha => SectionData.front ha) hp) h₀

theorem return_fixed (hl : Launch ε η d C r) {M : ℝ} (hM : 0 < M)
    (hne : (leftSection d M C (20*r)).Nonempty)
    (hm : MapsTo (returnMap hε hη r) (leftSection d M C (20*r)) (leftSection d M C (20*r))) :
    ∃ p ∈ leftSection d M C (20*r), returnMap hε hη r p = p := by
  let S := leftSection d M C (20*r)
  let f := returnMap (d := d) hε hη r
  have hk : IsCompact (closure (f '' S)) :=
    (section_compact d C (20*r) hM).of_isClosed_subset isClosed_closure
      (closure_mono hm.image_subset)
  exact (section_coordinates hl.section_above).fixed_point hk
    (hne.image f).closure (return_closure hε hη hl hM hm) (returnMap_cont hε hη hl)
      (fun p hp => subset_closure (mem_image_of_mem f hp))

end PeriodicFronts

