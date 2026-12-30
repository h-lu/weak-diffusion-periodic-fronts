module
public import Solutions.FreeGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The regular lift of the physical flow and its strong initial trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η s t : ℝ}

/-- The unique state in the Sobolev graph where the physical value belongs
to that graph. The unused value at zero for rough data is filled by the
state at time one. The actual trace is always taken in D. -/
def evolveX (hε : 0 < ε) (hη : 0 < η) : Evolution d := by
  classical
  exact fun q t =>
    if h : ∃ x : X d, base x = evolveD hε hη q t then h.choose
    else (evolveD_regular hε hη q one_pos).choose

theorem evolveX_base (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    base (evolveX hε hη q t) = evolveD hε hη q t := by
  have h := evolveD_regular hε hη q ht
  rw [evolveX, dite_eq_left h]
  exact h.choose_spec

@[simp] theorem evolveX_zero (hε : 0 < ε) (hη : 0 < η) (x : X d) :
    evolveX hε hη (base x) 0 = x := by
  have h : ∃ y : X d, base y = evolveD hε hη (base x) 0 :=
    ⟨x, (evolveD_zero hε hη _).symm⟩
  apply base_injective
  rw [evolveX,dite_eq_left h,h.choose_spec,evolveD_zero]

theorem evolveX_base_nonneg (hε : 0 < ε) (hη : 0 < η) (x : X d) (ht : 0 ≤ t) :
    base (evolveX hε hη (base x) t) = evolveD hε hη (base x) t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,evolveX_zero,evolveD_zero]
  exact evolveX_base hε hη _ h

theorem evolveX_trace (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    EqOn (fromTrace q (evolveX hε hη q)) (evolveD hε hη q) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · simp [← h,fromTrace]
  rw [fromTrace, ite_eq_right h.ne',evolveX_base hε hη _ h]

theorem Mild.congr (hε : 0 < ε) (hη : 0 < η) {q : D d} {Y Z : ℝ → D d}
    (hy : Mild ε η q Y) (he : EqOn Z Y (Ici 0)) : Mild ε η q Z := by
  rw [mild_iff_segments hε hη] at hy ⊢
  intro T hT
  have h : EqOn (ambientPath Z) (ambientPath Y) (Icc 0 T) :=
    fun _ ht => congrArg Subtype.val (he ht.1)
  refine ⟨(hy T hT).1.congr h,fun t ht => ?_⟩
  exact (h ht).trans (((hy T hT).2 ht).trans (advance_congr
    (h.symm.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))) _ _ _))

theorem evolveX_mild (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    Mild ε η q (fromTrace q (evolveX hε hη q)) :=
  (evolveD_mild hε hη q).congr hε hη (evolveX_trace hε hη q)

theorem evolveX_restart (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 < s) (ht : 0 ≤ t) :
    evolveX hε hη (base (evolveX hε hη q s)) t = evolveX hε hη q (s+t) := by
  apply base_injective
  rw [evolveX_base_nonneg hε hη _ ht,evolveX_base hε hη q (add_pos_of_pos_of_nonneg hs ht),
    evolveX_base hε hη q hs,evolveD_add hε hη _ hs.le ht]

theorem evolveX_trace_estimate (hε : 0 < ε) (hη : 0 < η) (x : X d) (ht : 0 < t)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ s ∈ Ioo 0 t, |amplitude hε hη (base x) s| ≤ M)
    (hc : nonlinearCost ε M t ≤ 1/2) :
    dist (evolveX hε hη (base x) t) x ≤ dist (evolveD hε hη (base x) t) (base x)
      + √(dist (evolveD hε hη (base x) t) (base x))
      + 2 * max (traceError ε M t x 1) (traceError ε M t x 2) := by
  rw [← evolveX_base hε hη (base x) ht]
  apply regular_dist_estimate
  intro n hn h hh
  unfold deltaN
  rw [evolveX_base hε hη (base x) ht]
  refine (trace_difference hε hη x ht hM hm hc hh hn).weaken
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases hn with rfl | rfl
  · exact le_max_left _ _
  exact le_max_right _ _

theorem evolveX_cont_zero (hε : 0 < ε) (hη : 0 < η) (x : X d) :
    ContinuousWithinAt (evolveX hε hη (base x)) (Ici 0) 0 := by
  obtain ⟨M,hM,hm⟩ := flowBound_ball (d := d) hε hη zero_le_one (norm_nonneg (base x).val)
  obtain ⟨τ,hτ,hτ',hc⟩ := short_nonlinearCost ε (7*M) one_pos
  have hy : Tendsto (evolveD hε hη (base x)) (𝓝[≥] 0) (𝓝 (base x)) := by
    simpa only [evolveD_zero] using
      ((evolveD_mild hε hη (base x)).2.1 0 le_rfl).tendsto
  have hd := hy.dist (tendsto_const_nhds (x := base x))
  have hl := (hd.add hd.sqrt).add ((((traceError_cont hε (7*M) x 1).max
    (traceError_cont hε (7*M) x 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ici 0)) |>.const_mul 2)
  simp only [traceError_zero hε, max_self,dist_self,Real.sqrt_zero,
    mul_zero,add_zero] at hl
  rw [ContinuousWithinAt, evolveX_zero, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hτ)] with t ht ht'
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · simp [← h,traceError_zero hε]
  exact evolveX_trace_estimate hε hη x h (by positivity)
    (fun s hs => (hm _ le_rfl).amplitude ⟨hs.1.le,hs.2.le.trans (le_trans ht' hτ')⟩)
    (((nonlinearCost_mono hε (by positivity) ht').trans hc).trans (by norm_num))

end PeriodicFronts
