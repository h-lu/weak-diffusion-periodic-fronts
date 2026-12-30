module
public import Solutions.GaugeSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# All spatial derivatives have the same limit on nearby past slices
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

namespace UniformBatch
variable (h : UniformBatch A W k K L C)
include h


theorem freeze_of_values (hu : Past A U) (hf : Mix.Smooth f)
    (he : ∀ x ∈ openLevels, Tendsto (fun i => (A i).shape (U i) x) atTop (𝓝 (f x))) :
    Snapshot A U f := by
  refine ⟨hu,hf,fun n x hx => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro z hz
  have hi : Tendsto (fun j => (z j).1) atTop atTop := tendsto_fst.comp hz
  have hy : Tendsto (fun j => (z j).2) atTop (𝓝 x) := tendsto_snd.comp hz
  obtain ⟨σ,hσ,hj⟩ := strictMono_subseq_of_tendsto_atTop hi
  obtain ⟨τ,hτ,g,hg⟩ := (h.along hj).extract (hu.along _)
  have ht := hj.comp hτ
  have hfg : EqOn f g openLevels := fun y hv =>
    tendsto_nhds_unique ((he y hv).comp ht.tendsto_atTop) (hg.values.point hv)
  rw [(hfg.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).iteratedDeriv_eq n]
  exact ⟨σ ∘ τ,(hg.jets n).along hx tendsto_id (hy.comp (hσ.comp hτ).tendsto_atTop)⟩

theorem freeze (hs : Snapshot A T f) (hu : Past A U) (ho : Twin.Offset T U D) :
    Snapshot A U f := by
  refine h.freeze_of_values hu hs.smooth (fun x hx => ?_)
  simpa only [sub_zero,sub_sub_cancel] using (hs.values.point hx).sub (h.offset_zero hu ho hx)

theorem before (hs : Snapshot A T f) (hu : Past A U) (ho : Twin.Offset U T D) :
    Snapshot A U f := by
  refine h.freeze_of_values hu hs.smooth (fun x hx => ?_)
  simpa only [zero_add,sub_add_cancel] using (h.offset_zero hs.past ho hx).add (hs.values.point hx)


end UniformBatch

end Gauge

end PastFlow

end Attract

end PeriodicFronts
