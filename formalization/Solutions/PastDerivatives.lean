module
public import Solutions.PastMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative limits on time-dependent intervals with a common interior
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {α : Type*} [TopologicalSpace α] {U₀ : ℕ → Vector}

def Joint (F : ℕ → α → ℝ) (f : α → ℝ) :=
  ∀ x, Tendsto (Function.uncurry F) (horizon ×ˢ 𝓝 x) (𝓝 (f x))

theorem Joint.point {F : ℕ → α → ℝ} {v : α → ℝ} (h : Joint F v) (x : α) :
    Tendsto (fun i => F i x) horizon (𝓝 (v x)) :=
  (h x).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Joint.cont {F : ℕ → α → ℝ} {v : α → ℝ} (h : Joint F v) : Continuous v := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨_,ha,_,hb,he⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x) (δ/2) (half_pos hδ))
  filter_upwards [hb] with y hy
  exact (le_of_tendsto (((h.point y).dist (tendsto_const_nhds (x := v x))))
    (ha.mono fun _ hi => (he hi hy).le)).trans_lt (half_lt_self hδ)

theorem Joint.derivative {F H : ℕ → ℝ → ℝ} {v w : ℝ → ℝ} (h : Joint H w)
    (hf : ∀ x, Tendsto (fun i => F i x) horizon (𝓝 (v x)))
    (hd : ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝 x, HasDerivAt (F z.1) (H z.1 z.2) z.2) :
    HasDerivAt v (w x) x := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := H) ?_ hd (Eventually.of_forall hf)
  refine Metric.tendstoUniformlyOnFilter_iff.mpr fun δ hδ => ?_
  have hi := ((h.cont.continuousAt.tendsto (x := x)).comp
    (tendsto_snd (f := horizon))).dist (h x)
  rw [dist_self] at hi
  exact hi.eventually_lt_const hδ

theorem Controlled.charge (h : Controlled U₀) :
    Continuous (Vector.limit U₀).e :=
  Joint.cont (F := fun i => (U₀ i).e) fun _ => h.field_along tendsto_fst tendsto_snd

theorem Controlled.spatial (h : Controlled U₀) :
    Continuous (Function.uncurry (Vector.limit U₀).G) ∧
    Continuous (Function.uncurry (Vector.limit U₀).h) ∧
    Continuous (Function.uncurry (Vector.limit U₀).k) := by
  refine ⟨Joint.cont (F := fun i => Function.uncurry (U₀ i).G) ?_,
    Joint.cont (F := fun i => Function.uncurry (U₀ i).h) ?_,
    Joint.cont (F := fun i => Function.uncurry (U₀ i).k) ?_⟩
  · exact fun z => h.mass_along tendsto_fst ((continuous_fst.tendsto z).comp tendsto_snd)
      ((continuous_snd.tendsto z).comp tendsto_snd)
  · exact fun z => h.first_along tendsto_fst ((continuous_fst.tendsto z).comp tendsto_snd)
      ((continuous_snd.tendsto z).comp tendsto_snd)
  · exact fun z => h.second_along tendsto_fst ((continuous_fst.tendsto z).comp tendsto_snd)
      ((continuous_snd.tendsto z).comp tendsto_snd)

theorem Controlled.derivs (h : Controlled U₀) (t x : ℝ) :
    HasDerivAt ((Vector.limit U₀).G t) ((Vector.limit U₀).h t x) x ∧
    HasDerivAt ((Vector.limit U₀).h t) ((Vector.limit U₀).k t x) x := by
  obtain ⟨C,hc⟩ := h t
  have ht : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
  constructor
  · refine Joint.derivative (H := fun i => (U₀ i).h t) (F := fun i => (U₀ i).G t)
      (w := (Vector.limit U₀).h t)
      (fun _ => h.first_along tendsto_fst tendsto_const_nhds tendsto_snd) (h.mass t) ?_
    exact (tendsto_fst.eventually hc).mono fun z hz => hz.first _ ht _
  refine Joint.derivative (H := fun i => (U₀ i).k t) (F := fun i => (U₀ i).h t)
    (w := (Vector.limit U₀).k t)
    (fun _ => h.second_along tendsto_fst tendsto_const_nhds tendsto_snd) (h.first t) ?_
  exact (tendsto_fst.eventually hc).mono fun z hz => hz.second _ ht _

end PastFlow

end Attract

end PeriodicFronts
