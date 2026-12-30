module
public import Solutions.ActualReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Closure of the observation identities under smooth compactness
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {H : ℕ → ST} {u : ST} {j : ℕ → ℕ} {τ s R Z k M : ℝ}
  {a b r z : ℕ → ℝ}

namespace SmoothLimit
variable (hc : SmoothLimit openLevels H u) (hj : Tendsto j atTop atTop)
  (ha : Tendsto a atTop (𝓝 τ)) (hr : Tendsto r atTop (𝓝 R))
include hc hj ha hr

theorem position (hZ : Z ∈ levels) (hz : Tendsto z atTop (𝓝 Z)) :
    Tendsto (fun i => shapePosition (H (j i) (a i)) (r i) (z i))
      atTop (𝓝 (shapePosition (u τ) R Z)) :=
  (hc.primitive.values.along (x := (τ,Z)) ⟨mem_univ _,levels_open hZ⟩ hj
    (ha.prodMk_nhds hz)).add (hr.mul hz)

theorem cost (hZ : Z ∈ levels) (hz : Tendsto z atTop (𝓝 Z)) :
    Tendsto (fun i => shapeCost (H (j i) (a i)) (r i) (z i))
      atTop (𝓝 (shapeCost (u τ) R Z)) :=
  ((hc.primitive.primitive.values.along (x := (τ,Z)) ⟨mem_univ _,levels_open hZ⟩ hj
    (ha.prodMk_nhds hz)).const_mul (-2)).add (((B_cont.tendsto Z).comp hz).mul hr)

theorem reading (hb : Tendsto b atTop (𝓝 s)) (hz : Tendsto z atTop (𝓝 Z))
    (he : ∀ᶠ i in atTop, Reading d k M (H (j i) (a i)) (b i) (r i) (z i)) :
    Reading d k M (u τ) s R Z := by
  have hk := he.exists.choose_spec.pos
  have hcut := ge_of_tendsto ((B_cont.tendsto Z).comp hz) (he.mono (fun _ hi => hi.cut))
  have hZ' : Z ∈ Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto hz
    (he.mono fun _ hi => ⟨hi.level.1,hi.level.2.le⟩)
  have hZ : Z ∈ levels := by
    refine ⟨hZ'.1,hZ'.2.lt_of_ne fun h => ?_⟩
    rw [h] at hcut
    norm_num [B] at hcut
    exact hk.not_ge hcut
  refine ⟨hk,isClosed_Icc.mem_of_tendsto hr (he.mono fun _ hi => hi.radius),
    hZ,hcut,fun y hy => ?_,fun y hy => ?_,?_,?_⟩
  · have hy' := hc.values.along (x := (τ,y)) ⟨mem_univ _,levels_open hy⟩ hj
      (ha.prodMk_nhds (tendsto_const_nhds (x := y)))
    exact isClosed_Icc.mem_of_tendsto ((hy'.add hr).const_mul (B y))
      (he.mono fun _ hi => hi.slope y hy)
  · have hp := hc.position hj ha hr hy tendsto_const_nhds
    have hq := hc.cost hj ha hr hy tendsto_const_nhds
    exact ⟨le_of_tendsto_of_tendsto (hp.const_mul (2*(1-y))) hq
      (he.mono fun _ hi => (hi.tail y hy).1),
      le_of_tendsto hq (he.mono fun _ hi => (hi.tail y hy).2)⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hc.position hj ha hr hZ hz)
      tendsto_const_nhds (he.mono fun _ hi => hi.crossing)
  exact tendsto_nhds_unique_of_eventuallyEq ((hc.cost hj ha hr hZ hz).sub
    (((hz.const_sub 1).const_mul 2).mul_const |d|)) (hb.sub_const (floorS d))
    (he.mono fun _ hi => hi.observation)

end SmoothLimit

theorem SmoothLimit.reading_subseq (hc : SmoothLimit openLevels H u) (hj : Tendsto j atTop atTop)
    (ha : Tendsto a atTop (𝓝 τ)) (hb : Tendsto b atTop (𝓝 s))
    (he : ∀ᶠ i in atTop, Reading d k M (H (j i) (a i)) (b i) (r i) (z i)) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∃ R Z, Reading d k M (u τ) s R Z ∧
      Tendsto (fun i => (r (l i),z (l i))) atTop (𝓝 (R,Z)) := by
  have hm : ∀ᶠ i in atTop, (r i,z i) ∈ Icc 0 M ×ˢ Icc (0:ℝ) 1 :=
    he.mono fun _ hi => ⟨hi.radius,Ico_subset_Icc_self hi.level⟩
  obtain ⟨⟨R,Z⟩,_,l,hl,hl'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hm.frequently
  have ht := hl.tendsto_atTop
  refine ⟨l,hl,R,Z,?_,hl'⟩
  exact hc.reading (hj.comp ht) (ha.comp ht) (r := r ∘ l)
    ((continuous_fst.tendsto _).comp hl') (hb.comp ht)
    (z := z ∘ l) ((continuous_snd.tendsto _).comp hl') (ht.eventually he)

theorem SmoothLimit.reading_limit (hc : SmoothLimit openLevels H u) (hj : Tendsto j atTop atTop)
    (ha : Tendsto a atTop (𝓝 τ)) (hb : Tendsto b atTop (𝓝 s))
    (he : ∀ᶠ i in atTop, Reading d k M (H (j i) (a i)) (b i) (r i) (z i))
    (hu : RegularSlope (u τ)) (hv : Reading d k M (u τ) s R Z) :
    Tendsto (fun i => (r i,z i)) atTop (𝓝 (R,Z)) := by
  apply tendsto_of_subseq_tendsto
  intro l hl
  obtain ⟨m,_,R',Z',hr,h⟩ := hc.reading_subseq (hj.comp hl) (ha.comp hl) (hb.comp hl)
    (r := r ∘ l) (z := z ∘ l) (hl.eventually he)
  obtain ⟨rfl,rfl⟩ := hv.unique hu hr
  exact ⟨m,h⟩

theorem SmoothLimit.regular (hc : SmoothLimit openLevels H u)
    (he : ∀ i t, RegularSlope (H i t)) (t : ℝ) : RegularSlope (u t) := by
  have ht {y : ℝ} (hy : y ∈ openLevels) :
      Tendsto (fun i => H i t y) atTop (𝓝 (u t y)) :=
    hc.values.point (x := (t,y)) ⟨mem_univ _,hy⟩
  refine ⟨hc.smooth t,fun y hy => ?_,fun x hx y hy hxy => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (ht (y := -y) (by rw [openLevels,mem_Ioo]; constructor <;> linarith [hy.1,hy.2]))
      (ht hy) (Eventually.of_forall fun i => (he i t).even _ hy)
  exact le_of_tendsto_of_tendsto (ht (levels_open hx)) (ht (levels_open hy))
    (Eventually.of_forall fun i => (he i t).inc hx hy hxy)

end PeriodicFronts
