module
public import Solutions.Spatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Continuous convergence on open sets
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {α β γ : Type*} [TopologicalSpace α] [MetricSpace β] {s : Set α}
  {F : ℕ → α → β} {g : α → β} {x : α}

/-- Convergence while the spatial or temporal argument also varies.
The neighborhoods are full neighborhoods at every point of the indicated set. -/
def ContinuousLimit (s : Set α) (F : ℕ → α → β) (g : α → β) : Prop :=
  ∀ x ∈ s, Tendsto (Function.uncurry F) (atTop ×ˢ 𝓝 x) (𝓝 (g x))

namespace ContinuousLimit

theorem along (h : ContinuousLimit s F g) (hx : x ∈ s)
    {l : Filter γ} {i : γ → ℕ} {y : γ → α} (hi : Tendsto i l atTop) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun j => F (i j) (y j)) l (𝓝 (g x)) :=
  (h x hx).comp (hi.prodMk hy)

theorem point (h : ContinuousLimit s F g) (hx : x ∈ s) :
    Tendsto (fun j => F j x) atTop (𝓝 (g x)) :=
  h.along hx tendsto_id tendsto_const_nhds

theorem reindex (h : ContinuousLimit s F g) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    ContinuousLimit s (F ∘ i) g :=
  fun _ hx => h.along hx (hi.comp tendsto_fst) tendsto_snd

theorem mono (h : ContinuousLimit s F g) {t : Set α} (ht : t ⊆ s) :
    ContinuousLimit t F g := fun x hx => h x (ht hx)

theorem compose [TopologicalSpace γ] (h : ContinuousLimit s F g) {u : Set γ} {f : γ → α}
    (hf : ∀ x ∈ u, ContinuousAt f x) (hs : MapsTo f u s) :
    ContinuousLimit u (fun i x => F i (f x)) (fun x => g (f x)) :=
  fun x hx => h.along (hs hx) tendsto_fst ((hf x hx).tendsto.comp tendsto_snd)

theorem continuousOn (h : ContinuousLimit s F g) : ContinuousOn g s := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x hx) (ε/2) (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,hb.filter_mono nhdsWithin_le_nhds] with y hy hb'
  exact lt_of_le_of_lt (le_of_tendsto ((h.point hy).dist tendsto_const_nhds)
    (ha.mono fun _ hi => (hab hi hb').le)) (half_lt_self hε)

theorem locally (h : ContinuousLimit s F g) : TendstoLocallyUniformlyOn F g atTop s := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x hx) (ε/2) (half_pos hε))
  have hc := Metric.tendsto_nhds.mp (h.continuousOn x hx) (ε/2) (half_pos hε)
  refine ⟨_,hc.and (hb.filter_mono nhdsWithin_le_nhds),?_⟩
  filter_upwards [ha] with i hi y hy
  have hm : dist (F i y) (g x) < ε/2 := hab hi hy.2
  rw [dist_comm] at hm
  exact (dist_triangle _ (g x) _).trans_lt (by linarith only [hy.1,hm])

theorem compact (h : ContinuousLimit s F g) {K : Set α} (hs : K ⊆ s) (hk : IsCompact K) :
    TendstoUniformlyOn F g atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp (h.mono hs).locally

theorem congr {H : ℕ → α → β} (h : ContinuousLimit s F g)
    (hs : IsOpen s) (he : ∀ᶠ i in atTop, EqOn (F i) (H i) s) : ContinuousLimit s H g := by
  intro x hx
  refine (h x hx).congr' ?_
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually (hs.eventually_mem hx)]
    with p hp hq
  exact hp hq

end ContinuousLimit
end PeriodicFronts
