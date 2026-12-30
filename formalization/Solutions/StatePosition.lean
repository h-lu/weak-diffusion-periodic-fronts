module
public import Solutions.PointTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dependence of inverse coordinates on the physical state

All assertions about the inverse on a set are restricted to states
carrying the classical strictly increasing representative.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Real Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def stateN (q : X d) : ℝ → ℝ := by
  classical
  exact if h : ∃ f, Continuous f ∧ f =ᵐ[volume] density (base q) then h.choose else density (base q)

def stateLevel (q : X d) (x : ℝ) := 2 * stateN q (d+x) - 1
def stateQ (q : X d) : ℝ → ℝ := Function.invFun (stateLevel q)
def stateV (q : X d) (y : ℝ) := 1 / (2 * deriv (stateN q) (d+stateQ q y))
def stateR (q : X d) := 4 * cumulative q d

theorem stateN_version {f : ℝ → ℝ} (hc : Continuous f)
    (he : f =ᵐ[volume] density (base q)) : stateN q = f := by
  have h : ∃ g, Continuous g ∧ g =ᵐ[volume] density (base q) := ⟨f,hc,he⟩
  rw [stateN,dite_eq_left h]
  exact Measure.eq_of_ae_eq (h.choose_spec.2.trans he.symm) h.choose_spec.1 hc

namespace FullProfile

theorem stateN_eq (h : FullProfile ε Y n) (t : ℝ) : stateN (Y t) = n t :=
  stateN_version (h.space t).continuous (h.version t)

theorem stateLevel_eq (h : FullProfile ε Y n) (t : ℝ) :
    stateLevel (Y t) = levelFn d n t := by
  unfold stateLevel
  rw [h.stateN_eq]
  rfl

theorem stateQ_eq (h : FullProfile ε Y n) (t : ℝ) :
    stateQ (Y t) = quantile d n t := congrArg Function.invFun (h.stateLevel_eq t)

theorem stateV_eq (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    stateV (Y t) y = Plan.slope (quantile d n) t y := by
  rw [stateV,h.stateQ_eq,h.stateN_eq,h.slope_eq t hy]

theorem stateR_eq (h : FullProfile ε Y n) (t : ℝ) :
    stateR (Y t) = shift (quantile d n) t := by
  rw [stateR,h.shift_eq,h.cumulative_eq,centredMass,sensor,Function.comp_apply]
  ring

end FullProfile

namespace Invariant
variable {α : Type*} {l : Filter α} {P : α → X d} {f : α → ℝ}

theorem stateN_spec (h : Invariant ε η K) (hp : p ∈ K) :
    ContDiff ℝ 2 (stateN p) ∧ stateN p =ᵐ[volume] density (base p) ∧
    ∀ x, 0 < deriv (stateN p) x := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateN_eq]
  exact ⟨(hn.classical.2.2.2.2 _ (mem_univ 0)).2.1,hn.version 0,hn.pos 0⟩

theorem stateN_tendsto (h : Invariant ε η K) (hp : p ∈ K) (he : ∀ᶠ i in l, P i ∈ K)
    (hl : Tendsto P l (𝓝 p)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => stateN (P i) (f i)) l (𝓝 (stateN p x)) ∧
    Tendsto (fun i => deriv (stateN (P i)) (f i)) l (𝓝 (deriv (stateN p) x)) := by
  obtain ⟨hc,hv,_⟩ := h.stateN_spec hp
  have hh := (tendsto_iff_dist_tendsto_zero.mp
    (((continuous_jet d).tendsto p).comp hl)).const_mul 2
  rw [mul_zero] at hh
  have hb := he.mono (fun i hi => point_gap (h.stateN_spec hi).1 hc
    (h.stateN_spec hi).2.1 hv (f i))
  constructor
  · refine tendsto_of_tendsto_of_dist ((hc.continuous.tendsto x).comp hf)
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
    filter_upwards [hb] with i hi
    rw [dist_comm,Real.dist_eq]
    exact hi.1
  refine tendsto_of_tendsto_of_dist (((hc.continuous_deriv (by norm_num)).tendsto x).comp hf)
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [hb] with i hi
  rw [dist_comm,Real.dist_eq]
  exact hi.2

theorem level_inc (h : Invariant ε η K) (hp : p ∈ K) : StrictMono (stateLevel p) := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateLevel_eq]
  exact hn.level_inc 0

theorem level_stateQ (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    stateLevel p (stateQ p y) = y := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateQ_eq,hn.stateLevel_eq,hn.level_quantile 0 hy]

theorem stateQ_tendsto (h : Invariant ε η K) (hp : p ∈ K) (he : ∀ᶠ i in l, P i ∈ K)
    (hl : Tendsto P l (𝓝 p)) (hy : y ∈ openLevels) (hf : Tendsto f l (𝓝 y)) :
    Tendsto (fun i => stateQ (P i) (f i)) l (𝓝 (stateQ p y)) := by
  have hu (x : ℝ) : Tendsto (fun i => stateLevel (P i) x) l (𝓝 (stateLevel p x)) :=
    (((h.stateN_tendsto hp he hl tendsto_const_nhds).1).const_mul 2).sub_const 1
  have hv := hf.eventually (isOpen_Ioo.mem_nhds hy)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hm := h.level_inc hp ha
    rw [h.level_stateQ hp hy] at hm
    filter_upwards [he,hv,(hu a).eventually_lt hf hm] with i hi hy' hi'
    exact (h.level_inc hi).lt_iff_lt.mp (hi'.trans_eq (h.level_stateQ hi hy').symm)
  intro b hb
  have hm := h.level_inc hp hb
  rw [h.level_stateQ hp hy] at hm
  filter_upwards [he,hv,hf.eventually_lt (hu b) hm] with i hi hy' hi'
  exact (h.level_inc hi).lt_iff_lt.mp ((h.level_stateQ hi hy').trans_lt hi')

theorem stateV_cont (h : Invariant ε η K) :
    ContinuousOn (Function.uncurry stateV) (K ×ˢ openLevels) := by
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  let l := 𝓝[K ×ˢ openLevels] (p,y)
  have h₁ : Tendsto Prod.fst l (𝓝 p) := continuous_fst.continuousWithinAt
  have h₂ : Tendsto Prod.snd l (𝓝 y) := continuous_snd.continuousWithinAt
  have he : ∀ᶠ z in l, z.1 ∈ K := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz.1
  have hv := h.stateQ_tendsto hp he h₁ hy h₂
  have hn := (h.stateN_tendsto hp he h₁ (hv.const_add d)).2
  exact tendsto_const_nhds.div (hn.const_mul 2)
    (mul_pos (by norm_num) ((h.stateN_spec hp).2.2 _)).ne'

theorem stateR_cont (h : Invariant ε η K) : ContinuousOn stateR K := by
  intro p hp
  apply Tendsto.const_mul
  have hd := (tendsto_iff_dist_tendsto_zero.mp
    ((continuous_base _).continuousWithinAt (x := p) (s := K))).const_mul 2
  rw [mul_zero] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.dist_eq]
  exact h.cumulative_dist hq hp _

end Invariant
end PeriodicFronts
