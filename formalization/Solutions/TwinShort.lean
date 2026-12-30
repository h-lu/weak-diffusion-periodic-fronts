module
public import Solutions.TwinFubini
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating uniformly over intervals of bounded length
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

variable {J : ℕ → ℝ → ℝ}

theorem uniform_short (ht : ∀ i, T i ≤ U i)
    (hh : ∀ S : ℕ → ℝ, (∀ i, S i ∈ Icc (T i) (U i)) →
      Tendsto (fun i => J i (S i)) atTop (𝓝 0)) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (T i) (U i), |J i t| ≤ δ := by
  have ha (i : ℕ) : ∃ t ∈ Icc (T i) (U i),
      |J i t| ≤ δ → ∀ z ∈ Icc (T i) (U i), |J i z| ≤ δ := by
    by_cases h : ∀ z ∈ Icc (T i) (U i), |J i z| ≤ δ
    · exact ⟨T i,left_mem_Icc.mpr (ht i),fun _ => h⟩
    push Not at h
    obtain ⟨t,h₁,h₂⟩ := h
    exact ⟨t,h₁,fun he => (h₂.not_ge he).elim⟩
  choose S hm hs using ha
  have hu := (hh S hm).abs
  rw [abs_zero] at hu
  exact (hu.eventually_lt_const hδ).mono fun i hi => hs i hi.le

theorem integral_short (ht : ∀ i, T i ≤ U i) (hu : ∀ i, U i-T i ≤ C)
    (hh : ∀ S : ℕ → ℝ, (∀ i, S i ∈ Icc (T i) (U i)) →
      Tendsto (fun i => J i (S i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in Icc (T i) (U i), J i t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hm : Tendsto (fun x : ℝ => x*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const C)
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (hn.and (hm.eventually_lt_const he)).exists
  filter_upwards [uniform_short ht hh hd] with i hi
  rw [Real.dist_eq,sub_zero]
  exact ((Coupling.segment_bound (ht i) hi).trans (mul_le_mul_of_nonneg_left
    (hu i) hd.le)).trans_lt hδ

end Twin

end PeriodicFronts
