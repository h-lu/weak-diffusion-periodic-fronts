module
public import Solutions.GaugeGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Green slices for the finite histories and their smooth limits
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


theorem UniformBatch.slice (h : UniformBatch A W k K L C) (ht : t ≤ (A i).cutoff) :
    Slice ((A i).shape t) C :=
  ⟨h.weighted i t ht,h.bound_pos,(h.valid i).shape_smooth t,
    fun _ hx => (h.valid i).shape_even ht hx,strip_zero _⟩

namespace Snapshot
variable (hs : Snapshot A T f)
include hs

theorem height : ContinuousLimit openLevels
    (fun i => potential ((A i).shape (T i))) (potential f) := by
  intro x hx
  exact (hs.values x hx).div ((B_cont.tendsto x).comp tendsto_snd) (B_pos hx).ne'

theorem gradient : ContinuousLimit openLevels
    (fun i => prior ((A i).shape (T i))) (prior f) :=
  fun x hx => (hs.first x hx).const_mul _

theorem curvature : ContinuousLimit openLevels
    (fun i => density ((A i).shape (T i))) (density f) :=
  fun x hx => (hs.second x hx).const_mul _

theorem slice (h : UniformBatch A W k K L C) : Slice f C := by
  have hh (i) := h.weighted i _ (hs.past i)
  refine ⟨⟨fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩,h.bound_pos,hs.smooth,
    fun _ hx => hs.even h.toBatch hx,hs.zero⟩
  · exact le_of_tendsto (hs.values.point hx).abs (Eventually.of_forall fun i => (hh i).value x hx)
  · exact le_of_tendsto ((hs.first.point hx).const_mul (B x)).abs
      (Eventually.of_forall fun i => (hh i).first x hx)
  rw [Mix.dxx_eq hs.smooth hx,Mix.dx]
  refine le_of_tendsto (((hs.second.point hx).const_mul (B x^2)).sub
    (((hs.first.point hx).const_mul (B x)).const_mul (2*x))).abs ?_
  refine Eventually.of_forall fun i => ?_
  have hu := (hh i).second x hx
  rwa [Mix.dxx_eq ((h.valid i).shape_smooth _) hx,Mix.dx] at hu

end Snapshot

theorem Slice.zero_at_origin (hf : Slice f C) : potential f 0 = 0 := by
  rw [potential,hf.zero,zero_div]

theorem Slice.profile_eq (hf : Slice f C) (hx : x ∈ levels) :
    Twin.profile (prior f) x = potential f x := by
  have hd (u) (hu : u ∈ openLevels) : HasDerivAt (fun y => -(1/2)*f y) (prior f u) u :=
    (Mix.diff hf.smooth hu).const_mul _
  have hc : ContinuousOn (prior f) openLevels :=
    continuousOn_const.mul (Mix.diff_smooth hf.smooth).continuousOn
  rw [Twin.profile,anchored,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hy => hd _ (level_segment (levels_open hx) hy)) (level_integral hc (levels_open hx)),
    hf.zero,potential]
  ring


end Gauge

end PastFlow

end Attract

end PeriodicFronts
