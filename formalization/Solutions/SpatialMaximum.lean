module
public import Solutions.Cumulative
import Mathlib.Tactic.Linarith

/-!
# Spatial maxima over a compact set of states

The tails need only vanish separately for each member. Uniform continuity
in the state, independently of x, suffices for the supremum argument.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
variable {d : ℝ} {K : Set (X d)} {f : X d → ℝ → ℝ}

theorem maximum_decaying {g : ℝ → ℝ} (hc : Continuous g)
    (hl : Tendsto g atBot (𝓝 0)) (hr : Tendsto g atTop (𝓝 0))
    {x : ℝ} (hx : 0 < g x) : ∃ y : ℝ, ∀ z, g z ≤ g y := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hl.eventually_lt_const hx)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hr.eventually_lt_const hx)
  have hs : x ∈ Icc a b := ⟨le_of_not_ge (fun h => (ha x h).false),
    le_of_not_ge (fun h => (hb x h).false)⟩
  obtain ⟨y,_,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hs⟩ hc.continuousOn
  refine ⟨y,fun z => ?_⟩
  rcases le_total z a with h|h
  · exact (ha z h).le.trans (hm hs)
  rcases le_total b z with h'|h'
  · exact (hb z h').le.trans (hm hs)
  exact hm ⟨h,h'⟩

theorem maximum_over_states (hk : IsCompact K)
    (hc : ∀ q ∈ K, Continuous (f q) ∧ Tendsto (f q) atBot (𝓝 0) ∧
      Tendsto (f q) atTop (𝓝 0))
    (hd : ∀ p ∈ K, ∀ q ∈ K, ∀ x, |f p x - f q x| ≤ 2 * dist (base p) (base q))
    {p : X d} (hp : p ∈ K) {x : ℝ} (hx : 0 < f p x) :
    ∃ q ∈ K, ∃ y, ∀ r ∈ K, ∀ z, f r z ≤ f q y := by
  let G (q : X d) := ⨆ x, f q x
  have hb (q : X d) (hq : q ∈ K) : BddAbove (range (f q)) := by
    by_cases h : ∃ z, 0 < f q z
    · obtain ⟨z,hz⟩ := h
      obtain ⟨y,hy⟩ := maximum_decaying (hc q hq).1 (hc q hq).2.1 (hc q hq).2.2 hz
      exact ⟨f q y,by rintro _ ⟨w,rfl⟩; exact hy w⟩
    push Not at h
    exact ⟨0,by rintro _ ⟨w,rfl⟩; exact h w⟩
  have h₁ (u : X d) (hu : u ∈ K) (v : X d) (hv : v ∈ K) :
      G u ≤ G v + 2*dist (base u) (base v) := by
    refine ciSup_le fun y => ?_
    have h' : f v y ≤ G v := le_ciSup (hb v hv) y
    linarith only [h',(abs_le.mp (hd u hu v hv y)).2]
  have hg : ContinuousOn G K := by
    intro u hu
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    have h' := (tendsto_iff_dist_tendsto_zero.mp
      ((continuous_base d).continuousWithinAt (x := u) (s := K))).const_mul 2
    rw [mul_zero] at h'
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h'
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Real.dist_eq,abs_le]
    have h'' := h₁ u hu v hv
    rw [dist_comm] at h''
    constructor <;> linarith [h₁ v hv u hu]
  obtain ⟨q,hq,hm⟩ := hk.exists_isMaxOn ⟨p,hp⟩ hg
  have hg' : 0 < G q := hx.trans_le ((le_ciSup (hb p hp) x).trans (hm hp))
  obtain ⟨z,hz⟩ : ∃ z, 0 < f q z := by
    by_contra! h
    exact hg'.not_ge (ciSup_le h)
  obtain ⟨y,hy⟩ := maximum_decaying (hc q hq).1 (hc q hq).2.1 (hc q hq).2.2 hz
  exact ⟨q,hq,y,fun u hu w => (le_ciSup (hb u hu) w).trans ((hm hu).trans (ciSup_le hy))⟩

end PeriodicFronts
