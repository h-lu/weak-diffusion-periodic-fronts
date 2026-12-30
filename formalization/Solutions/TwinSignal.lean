module
public import Solutions.TwinDrivers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A nonzero potential or primitive on a fixed compact interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Family.Valid
open Coupling
variable {A : Family d} (h₀ : A.Valid W V k K)
include h₀

theorem ns_small : Tendsto (fun i => 4*smallC k K*(root (A.η i))^2) atTop (𝓝 0) := by
  have hh := (sq_zero.comp h₀.approach.tendsto).const_mul (4*smallC k K)
  rw [mul_zero] at hh
  exact hh

theorem sensor_zero (t : ℕ → ℝ) :
    Tendsto (fun i => (A.H i).ns (t i)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun i => (h₀.good i).ns_estimate (h₀.pos i) _) h₀.ns_small

theorem not_quiet (hs : floorS d < sLow) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ¬(A.H i).Quiet k δ := by
  obtain ⟨δ,hd,hu⟩ := h₀.obstruction hs
  have hc := localC_pos (h₀.good 0).pos (h₀.good 0).big
  have hm := div_pos hd hc
  refine ⟨_,hm,?_⟩
  filter_upwards [hu,h₀.approach.2.1.eventually_lt_const hm,h₀.ns_small.eventually_lt_const hm]
    with i hi he hv hh
  obtain ⟨t,ht⟩ := hi
  have ha := (h₀.good i).quiet_demand (h₀.pos i) hh he.le hv.le t
  rw [mul_div_cancel₀ _ hc.ne'] at ha
  exact ht.not_ge ha

theorem signal (hs : floorS d < sLow) :
    ∃ b ∈ levels, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      ∃ t : ℝ, ∃ x ∈ Icc 0 b, δ < |(A.H i).height t x|+|(A.H i).first t x| := by
  obtain ⟨δ,hd,hu⟩ := h₀.not_quiet hs
  refine ⟨edge k,edge_mem (h₀.good 0).pos (h₀.good 0).upper,δ,hd,?_⟩
  filter_upwards [hu] with i hi
  unfold Quiet at hi
  push Not at hi
  exact hi

end Family.Valid

end Twin

end PeriodicFronts
