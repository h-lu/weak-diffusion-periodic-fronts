module
public import Solutions.GaugeBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving point convergence and a uniform test for the zero trace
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}


namespace Snapshot
variable (h : Snapshot A T f)
include h

theorem along (hσ : StrictMono σ) : Snapshot (A ∘ σ) (T ∘ σ) f :=
  ⟨h.past.along σ,h.smooth,fun n => (h.jets n).reindex hσ.tendsto_atTop⟩

theorem values : ContinuousLimit openLevels (fun i => (A i).shape (T i)) f := by
  simpa only [iteratedDeriv_zero] using h.jets 0

theorem first :
    ContinuousLimit openLevels (fun i => deriv ((A i).shape (T i))) (deriv f) := by
  simpa only [iteratedDeriv_one] using h.jets 1

theorem second : ContinuousLimit openLevels (fun i => deriv (deriv ((A i).shape (T i))))
    (deriv (deriv f)) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.jets 2

theorem zero : f 0 = 0 := by
  have he := h.values.point (levels_open zero_level)
  simp only [Sample.shape,strip_zero] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem even (hb : Batch A W k K) (hx : x ∈ openLevels) : f (-x) = f x := by
  have hn : -x ∈ openLevels := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  exact tendsto_nhds_unique (h.values.point hn) ((h.values.point hx).congr'
    (Eventually.of_forall fun i => ((hb.valid i).shape_even (h.past i) hx).symm))

omit h in
theorem small {G : ℕ → ℝ → ℝ} (hl : ContinuousLimit openLevels G g)
    (hz : EqOn g (fun _ => 0) openLevels) (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ x ∈ levels, k ≤ B x → |G i x| ≤ δ := by
  have hs : Icc 0 (Twin.Coupling.edge k) ⊆ openLevels := by
    intro x hx
    exact levels_open ⟨hx.1,hx.2.trans_lt (by unfold Twin.Coupling.edge; linarith only [hk])⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hl.compact hs isCompact_Icc) _ hδ]
    with i hi x hx hb
  have hh := hi x (Twin.Coupling.active hx hb)
  rw [dist_comm,Real.dist_eq,hz (levels_open hx),sub_zero] at hh
  exact hh.le

theorem vanishing (he : EqOn f (fun _ => 0) openLevels) (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ x ∈ levels, k ≤ B x → Local ((A i).shape (T i)) x δ := by
  have h₁ : EqOn (deriv f) (fun _ => 0) openLevels := fun x hx =>
    (he.deriv isOpen_Ioo hx).trans (deriv_const x 0)
  have h₂ : EqOn (deriv (deriv f)) (fun _ => 0) openLevels := fun x hx =>
    (h₁.deriv isOpen_Ioo hx).trans (deriv_const x 0)
  filter_upwards [small h.values he hk hδ,small h.first h₁ hk hδ,small h.second h₂ hk hδ]
    with i h₀ hu hv x hx hb using ⟨h₀ x hx hb,hu x hx hb,hv x hx hb⟩

end Snapshot


end Gauge

end PastFlow

end Attract

end PeriodicFronts
