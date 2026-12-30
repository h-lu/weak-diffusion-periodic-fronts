module
public import Solutions.ValidReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The frozen observation identities along the actual physical flow
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Q : Positions} {z : ℝ → ℝ} {W : Window} {A : Sample d} {k M : ℝ}

theorem Plan.InverseFlow.reading (h : InverseFlow ε Y Q z) (hn : FullProfile ε Y n)
    (hc : CompleteIn ε η K Y) (hK : Invariant ε η K)
    (hk : 0 < k) (hr : ∀ p ∈ K, stateR p ≤ scaleBound d)
    (hw : WeightedBounds (Y t) k M) :
    Reading d k (max M (scaleBound d)) (centered Q t) (sensor Y t) (shift Q t) (z t) := by
  have ht := (hc.2 t).1
  have he := h.2.2 t
  have hz := he.2.2.1
  have hf := hn.front t
  refine ⟨hk,?_,hz,?_,fun y hy => ?_,fun y hy => ?_,?_,?_⟩
  · rw [h.radius hn]
    exact ⟨by rw [hn.stateR_eq]; exact (hn.shift_pos _).le,(hr _ ht).trans (le_max_right _ _)⟩
  · rw [h.crossing hn]
    exact hw.1
  · rw [centered,sub_add_cancel,h.derivative hn _ (levels_open hy)]
    exact ⟨(hw.2 y hy).1,(hw.2 y hy).2.trans (le_max_left _ _)⟩
  · rw [← h.cost_formula hn t (levels_open hy),← h.position_formula hn t (levels_open hy)]
    refine ⟨?_,hK.dry_bound hr ht hy⟩
    rw [h.position hn _ (levels_open hy),← hn.stateQ_eq,stateQ_front,hf.state_cost]
    exact hf.cost_lower _
  · rw [← h.position_formula hn _ (levels_open hz)]
    exact he.2.2.2.1
  rw [← h.cost_formula hn _ (levels_open hz),h.crossing hn,hK.sensor_cost_eq ht,
    add_sub_cancel_right]
  rfl

theorem Plan.Sample.Legal.readings (h : A.Legal W) (hs : floorS d < sLow) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ ∀ᶠ i in atTop, ∀ t,
      Reading d k M (centered (A.Q i) t) (sensor (A.Y i) t)
        (shift (A.Q i) t) (A.z i t) := by
  obtain ⟨k,M,hk,hM,hw⟩ := weighted_small d hs W
  refine ⟨k,max M (scaleBound d),hk,lt_max_of_lt_left hM,?_⟩
  filter_upwards [hw.along h.1,(slab_small (hs.trans band_order).le
    (by norm_num : (0:ℝ)<1/2) le_rfl).along h.1] with i hi hr t
  obtain ⟨n,hn⟩ := h.profile i
  obtain ⟨ha,hv⟩ := h.2 i
  have hK := ha.invariant (h.1.1 i).1 (h.1.1 i).2
  exact hv.reading hn ha.2.1 hK hk (hr _ hK).radius (hi _ ha _ (ha.2.1.2 t).1)

theorem Plan.Visits.near_sensor (hv : Visits W ε η Y) (hc : Continuous (sensor Y))
    (t : ℝ) {s : ℝ} (hs : s ∈ band) :
    ∃ b, |b-t| ≤ 2*W.long ∧ |sensor Y b-s| ≤ W.error ε η := by
  obtain ⟨u,v,ht⟩ := hv
  have hh (i : ℤ) : v (i+1)-v i ∈ Icc W.short (2*W.long) := by
    obtain ⟨_,ha,_⟩ := ht i
    have hb := (ht (i+1)).1
    exact ⟨by linarith only [W.pos,ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
  obtain ⟨i,hi⟩ := chain_bracket W.pos (fun i => (hh i).1) t
  obtain ⟨_,ha,_,_,_,_,_,_,_,_,_,_,hu⟩ := ht i
  obtain ⟨hb,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := ht (i+1)
  have hv₀ : v i ≤ u (i+1) := by linarith only [ha.1,W.pos]
  have hv₁ : u (i+1) ≤ v (i+1) := by linarith only [hb.1,W.pos]
  have hi' (b : ℝ) (hb : b ∈ Icc (u (i+1)) (v (i+1))) : |b-t| ≤ 2*W.long := by
    rw [abs_le]
    constructor <;> linarith only [(hh i).2,hb.1,hb.2,hv₀,hi.1,hi.2]
  rcases lt_or_ge (sensor Y (u (i+1))) s with he|he
  · refine ⟨_,hi' _ (left_mem_Icc.mpr hv₁),?_⟩
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hu).1,hs.2,(abs_nonneg _).trans hu]
  rcases lt_or_ge s (sensor Y (v (i+1))) with he'|he'
  · refine ⟨_,hi' _ (right_mem_Icc.mpr hv₁),?_⟩
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hl).2,hs.1,(abs_nonneg _).trans hl]
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hv₁ hc.continuousOn ⟨he',he⟩
  exact ⟨b,hi' b hb,by rw [hb',sub_self,abs_zero]; exact (abs_nonneg _).trans hu⟩

namespace Plan.Sample

def diffusionTime (A : Sample d) (i : ℕ) (t : ℝ) := A.ε i*(t-A.origin i)

theorem Legal.physical_diffusion (h : A.Legal W) (i : ℕ) (t : ℝ) :
    A.physicalTime i (A.diffusionTime i t) = t := by
  rw [diffusionTime,physicalTime,mul_div_cancel_left₀ _ (h.1.1 i).1.ne',add_sub_cancel]

theorem Legal.sample_sensor (h : A.Legal W) (τ : ℝ) {s : ℝ} (hs : s ∈ band) :
    ∃ b : ℕ → ℝ, Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ) ∧
      Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 s) := by
  choose b hb hs' using fun i => (h.2 i).1.2.2.1.near_sensor
    (h.2 i).1.2.1.1.sensor_cont (A.physicalTime i τ) hs
  have hh := h.1.2.1.mul_const (2*W.long)
  rw [zero_mul] at hh
  refine ⟨b,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hh),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact hs' i) (W.small.tendsto.comp h.1.tendsto))⟩
  intro i
  have he := (h.1.1 i).1
  have hi : A.diffusionTime i (b i)-τ = A.ε i*(b i-A.physicalTime i τ) := by
    unfold diffusionTime physicalTime
    field_simp
    ring
  rw [Real.dist_eq,hi,abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left (hb i) he.le

end Plan.Sample
end PeriodicFronts
