module
public import Solutions.EntryDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Convex.Basic

/-!
# Two-sided physical velocities and analytic continuation into their image
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {y₀ v w : E}
  {a T : ℝ} {H : ℝ → Ambient}

/-- Directions actually induced by physical curves through a specified state. -/
def velocity (S : Set E) (y₀ v : E) : Prop :=
  ∃ f : ℝ → E, f 0 = y₀ ∧ (∀ᶠ r in 𝓝 (0:ℝ), f r ∈ S) ∧ HasDerivAt f v 0

theorem velocity.scale (h : velocity S y₀ v) (c : ℝ) : velocity S y₀ (c • v) := by
  obtain ⟨f,h₀,hf,hd⟩ := h
  have he : HasDerivAt (fun r : ℝ => c*r) c 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  have ht := he.continuousAt.tendsto
  simp only [mul_zero] at ht
  exact ⟨f ∘ (fun r => c*r),by simpa using h₀,ht.eventually hf,
    hd.scomp_of_eq 0 he (mul_zero c).symm⟩

theorem velocity.sum (h : velocity S y₀ v) (k : velocity S y₀ w) (hs : Convex ℝ S) :
    velocity S y₀ (v+w) := by
  obtain ⟨f,hf,hf',h₁⟩ := h.scale 2
  obtain ⟨g,hg,hg',h₂⟩ := k.scale 2
  let c : ℝ := 1/2
  have hc : 0 ≤ c := by unfold c; norm_num
  have hc₁ : c+c = 1 := by unfold c; norm_num
  have hc₂ : c*2 = 1 := by unfold c; norm_num
  refine ⟨fun r => c • f r + c • g r,?_,?_,?_⟩
  · change c • f 0 + c • g 0 = y₀
    rw [hf,hg,← add_smul,hc₁,one_smul]
  · filter_upwards [hf',hg'] with r hr hr'
    exact hs hr hr' hc hc hc₁
  · have hd := (h₁.const_smul c).add (h₂.const_smul c)
    simp only [smul_smul,hc₂,one_smul] at hd
    exact hd

def velocities (hs : Convex ℝ S) (hy : y₀ ∈ S) : Submodule ℝ E where
  carrier := {v | velocity S y₀ v}
  zero_mem' := ⟨fun _ => y₀,rfl,Eventually.of_forall fun _ => hy,hasDerivAt_const 0 _⟩
  add_mem' := fun hv hw => velocity.sum hv hw hs
  smul_mem' := fun c _ hv => velocity.scale hv c

/-- Analytic continuation after composition with the quotient by a closed
subspace works even when the original operator range is not closed. -/
theorem continue_into (L : Submodule ℝ Ambient) (hL : IsClosed (L : Set Ambient))
    (hh : AnalyticOnNhd ℝ H (Ioo 0 T)) (ha : 0 < a) (ht : a < T)
    (he : ∀ s ∈ Ioo (0:ℝ) a, H s ∈ L) :
    ∀ s ∈ Ioo (0:ℝ) T, H s ∈ L := by
  let : IsClosed (L : Set Ambient) := hL
  have hc : AnalyticOnNhd ℝ (fun s => L.mkQL (H s)) (Ioo 0 T) :=
    fun s hs => (L.mkQL.analyticAt _).comp (hh s hs)
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hn : (fun s => L.mkQL (H s)) =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hb hb'] with s hs
    exact (Submodule.Quotient.mk_eq_zero L).mpr (he s hs)
  have hi := hc.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_Ioo (0:ℝ) T).isPreconnected ⟨hb,hb'.trans ht⟩ hn
  exact fun s hs => (Submodule.Quotient.mk_eq_zero L).mp (hi hs)

theorem crossing_velocity (hs : Convex ℝ S) (hy : y₀ ∈ S)
    (L : E →L[ℝ] Ambient) (ha : 0 < a) (ht : a < T)
    (hh : AnalyticOnNhd ℝ H (Ioo 0 T)) (hp : Tendsto H (𝓝[<] T) (𝓝 pure))
    (he : ∀ s ∈ Ioo (0:ℝ) a, ∃ v, velocity S y₀ v ∧ L v = H s) :
    ∃ v, velocity S y₀ v ∧ crossing (L v) := by
  let D := (velocities hs hy).map L.toLinearMap
  have hi := continue_into D.topologicalClosure D.isClosed_topologicalClosure hh ha ht
    (fun s hs => D.le_topologicalClosure (he s hs))
  have hm : pure ∈ D.topologicalClosure := by
    apply D.isClosed_topologicalClosure.mem_of_tendsto hp
    filter_upwards [Ioo_mem_nhdsLT (ha.trans ht)] with s hs
    exact hi s hs
  change pure ∈ closure (D : Set Ambient) at hm
  obtain ⟨z,hz,v,hv,hv'⟩ := mem_closure_iff.mp hm _ open_crossing pure_crossing
  exact ⟨v,hv,show crossing (L v) from (show L v = z from hv').symm ▸ hz⟩

end FieldCone
end PeriodicFronts
