module
public import Solutions.ClosureShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the two first crossing times on the original data space
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {a b c A B' C r M j L : ℝ} {E s : ℝ → ℝ} {ι : Type*} {l : Filter ι}
  {U V : ι → ℝ → ℝ} {u v : ι → ℝ} {P : ι → D d}

/-- A sublimit of first hitting times must be the first hit, by transversality. -/
theorem GateRun.limit [l.NeBot] (h : GateRun E s j L a b r)
    (he : ∀ᶠ i in l, GateRun (U i) (V i) j L (u i) (v i) r)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 c)) (hc : a < c)
    (h₁ : Tendsto (fun i => U i (v i)) l (𝓝 (E c)))
    (h₂ : ∀ t, a < t → Tendsto (fun i => U i t) l (𝓝 (E t))) : c = b := by
  have hj : E c = j := tendsto_nhds_unique h₁
    (tendsto_const_nhds.congr' (he.mono fun _ hi => hi.endpoint.symm))
  rcases lt_trichotomy c b with hb|hb|hb
  · exact False.elim ((h.first c ⟨hc.le,hb⟩).ne hj)
  · exact hb
  have hd := (differentiableAt_of_deriv_ne_zero h.transverse.ne').hasDerivAt
  obtain ⟨x,hx,hx'⟩ := (Eventually.and (Ioo_mem_nhdsGT hb : ∀ᶠ x in 𝓝[>] b, x ∈ Ioo b c)
    (derivative_negative_right hd.neg (neg_neg_of_pos h.transverse))).exists
  have ha := h.later.trans hx.1
  have ht : j < E x := h.endpoint.symm.trans_lt (neg_lt_neg_iff.mp hx')
  obtain ⟨i,hi,hi',hi'',hi'''⟩ := (he.and ((hu.eventually_lt_const ha).and
    ((hv.eventually_const_lt hx.2).and ((h₂ x ha).eventually_const_lt ht)))).exists
  exact False.elim ((hi.first x ⟨hi'.le,hi''⟩).not_ge hi'''.le)

def tripTimes (hε : 0 < ε) (hη : 0 < η) (r : ℝ) (p : D d) : ℝ × ℝ :=
  Classical.epsilon (fun z : ℝ × ℝ => SectionTrip (evolveD hε hη p) r z.1 z.2)

def returnMap (hε : 0 < ε) (hη : 0 < η) (r : ℝ) (p : D d) :=
  evolveD hε hη p (tripTimes hε hη r p).2

theorem SectionTrip.unique {Y : ℝ → D d} (h : SectionTrip Y r a b) (g : SectionTrip Y r A B') :
    a = A ∧ b = B' := by
  have ha := h.right.unique g.right
  subst A
  exact ⟨rfl,h.left.unique g.left⟩

variable (hε : 0 < ε) (hη : 0 < η)

theorem SectionData.times (h : SectionData M C (20*r) p) (hl : Launch ε η d C r) :
    let z := tripTimes hε hη r p
    SectionTrip (evolveD hε hη p) r z.1 z.2 ∧
      1/40 ≤ z.1 ∧ 1/40 ≤ z.2-z.1 ∧ z.2 ≤ tripBound d C r := by
  intro z
  have hi := h.outgoing hε hη hl
  obtain ⟨a,b,ht,hb⟩ := hi.trip
  have hh : SectionTrip (evolveD hε hη p) r z.1 z.2 :=
    Classical.epsilon_spec (p := fun w : ℝ × ℝ =>
      SectionTrip (evolveD hε hη p) r w.1 w.2) ⟨(a,b),ht⟩
  obtain ⟨ha',hb'⟩ := hi.min_duration hh
  exact ⟨hh,ha',hb',(hh.unique ht).2.le.trans hb⟩

theorem trip_limit [l.NeBot] (hp : SectionData M C (20*r) p) (hl : Launch ε η d C r)
    (he : ∀ᶠ i in l, SectionData M C (20*r) (P i)) (hq : Tendsto P l (𝓝 p))
    {z : ℝ × ℝ} (hz : Tendsto (fun i => tripTimes hε hη r (P i)) l (𝓝 z)) :
    z = tripTimes hε hη r p := by
  let W := fun i => evolveD hε hη (P i)
  let τ := fun i => tripTimes hε hη r (P i)
  have h₁ : Tendsto (fun i => (τ i).1) l (𝓝 z.1) := (continuous_fst.tendsto _).comp hz
  have h₂ : Tendsto (fun i => (τ i).2) l (𝓝 z.2) := (continuous_snd.tendsto _).comp hz
  have ht := he.mono fun _ hi => hi.times hε hη hl
  have ha : 0 < z.1 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/40)
    (ge_of_tendsto h₁ (ht.mono fun _ hi => hi.2.1))
  have hb : z.1 < z.2 := sub_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/40)
    (ge_of_tendsto (h₂.sub h₁) (ht.mono fun _ hi => hi.2.2.1)))
  have hv := (hp.times hε hη hl).1
  have hf (t : ℝ) (ht : 0 < t) : Tendsto (fun i => field (W i t)) l
      (𝓝 (field (evolveD hε hη p t))) :=
    ((continuous_field d).tendsto _).comp (evolveD_tendsto hε hη ht hq tendsto_const_nhds)
  have ha' := hv.right.limit (U := fun i => field ∘ W i) (V := fun i => observe ∘ W i)
    (u := fun _ => 0) (v := fun i => (τ i).1) (ht.mono fun _ hi => hi.1.right)
    tendsto_const_nhds h₁ ha (((continuous_field d).tendsto _).comp
      (evolveD_tendsto hε hη ha hq h₁)) hf
  refine Prod.ext ha' ?_
  have hd := ((continuous_field d).tendsto _).comp (evolveD_tendsto hε hη (ha.trans hb) hq h₂)
  exact hv.left.limit (U := fun i => -(field ∘ W i)) (V := fun i => -(observe ∘ W i))
    (u := fun i => (τ i).1) (v := fun i => (τ i).2) (ht.mono fun _ hi => hi.1.left)
    (ha' ▸ h₁) h₂ (ha' ▸ hb) hd.neg
    (fun t ht => (hf _ (ha.trans (ha' ▸ ht))).neg)


theorem tripTimes_cont (hl : Launch ε η d C r) :
    ContinuousOn (tripTimes hε hη r) (leftSection d M C (20*r)) := by
  intro p hp
  change SectionData M C (20*r) p at hp
  apply tendsto_of_subseq_tendsto
  intro u hu
  have h := tendsto_nhdsWithin_iff.mp hu
  have he : ∀ᶠ i in atTop, SectionData M C (20*r) (u i) := h.2
  let τ := fun i => tripTimes hε hη r (u i)
  let K := Icc (0:ℝ) (tripBound d C r)
  have hK : IsCompact K := isCompact_Icc
  have ht : ∀ᶠ i in atTop, τ i ∈ K ×ˢ K := by
    filter_upwards [he] with i hi
    obtain ⟨hh,_,_,hb⟩ := hi.times hε hη hl
    exact ⟨⟨hh.right.later.le,hh.left.later.le.trans hb⟩,⟨hh.pos.le,hb⟩⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := (hK.prod hK).tendsto_subseq' ht.frequently
  have hh := trip_limit hε hη hp hl (hφ.tendsto_atTop.eventually he)
    (h.1.comp hφ.tendsto_atTop) hz
  exact ⟨φ,hh ▸ hz⟩

theorem returnMap_cont (hl : Launch ε η d C r) :
    ContinuousOn (returnMap hε hη r) (leftSection d M C (20*r)) := by
  intro p hp
  exact evolveD_tendsto hε hη (SectionData.times hε hη hp hl).1.pos
    (continuousWithinAt_id.tendsto) (((tripTimes_cont hε hη hl).snd p hp).tendsto)

end PeriodicFronts

