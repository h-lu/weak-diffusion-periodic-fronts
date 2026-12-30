module
public import Solutions.ModeNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial estimates proportional to the previous bound on a fixed strip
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


theorem zero_warp (f : ℝ → ℝ) : Zoom.warp 0 f = Twin.stretch f := by
  ext ξ
  simp [Zoom.warp,Mix.power,Twin.stretch]

theorem Reference.raw_estimate (h : Reference D₀ W k K ε η) (N : ℕ) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ ∀ {P : Mode} {s : ℝ},
      P.Equation ε η s (electric D₀.P.Y) D₀.P.Q D₀.P.z →
      ∀ {t C : ℝ}, 0 < C → (∀ u ∈ Icc (t-L) t, P.Bound C u) →
      ∀ ξ, |iteratedDeriv N (Twin.stretch (P.G t)) ξ| ≤ C*M := by
  have he := h.visc
  obtain ⟨V,M,hV,hM,hv⟩ := Zoom.estimates h.pos h.big
    (show 0 < 7/ε by positivity) zero_le_one N
  refine ⟨V/ε,M,by positivity,hM,?_⟩
  intro P s hp t C hc hu ξ
  have ha := hp.scale C⁻¹
  have hh := hv h (ha.eligible 0) t (fun u hu' => ha.tested he ((hu u hu').normalize hc)) ξ
  rw [zero_warp,show Twin.stretch ((P.scale C⁻¹).G t) =
      (fun x => C⁻¹*Twin.stretch (P.G t) x) from rfl,iteratedDeriv_const_mul_field,abs_mul,
      abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc] at hh
  exact hh

structure Mode.Jets (P : Mode) (C t : ℝ) : Prop extends P.Bound C t where
  first : ∀ x ∈ openLevels, |Mix.dx (P.G t) x| ≤ C
  second : ∀ x ∈ openLevels, |Mix.dxx (P.G t) x| ≤ C

theorem Reference.raw_jets (h : Reference D₀ W k K ε η) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ ∀ {P : Mode} {s : ℝ},
      P.Equation ε η s (electric D₀.P.Y) D₀.P.Q D₀.P.z →
      ∀ {t C : ℝ}, 0 < C → (∀ u ∈ Icc (t-L) t, P.Bound C u) → P.Jets (C*M) t := by
  obtain ⟨V,A,hV,hA,ha⟩ := h.raw_estimate 1
  obtain ⟨U,B,hU,hB,hb⟩ := h.raw_estimate 2
  refine ⟨V+U,1+A+B,by positivity,by positivity,?_⟩
  intro P s hp t C hc hu
  refine ⟨(hu t (right_mem_Icc.mpr (sub_le_self _ (by positivity)))).mono
    (le_mul_of_one_le_right hc.le (by linarith)),fun x hx => ?_,fun x hx => ?_⟩
  · have hv := ha hp (t := t) hc (fun u hv =>
      hu _ ⟨by linarith only [hv.1,hU],hv.2⟩) (artanh x)
    unfold Twin.stretch at hv
    rw [iteratedDeriv_one,Mix.dx_tanh (hp.space t),tanh_artanh hx] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  · have hv := hb hp (t := t) hc (fun u hv =>
      hu _ ⟨by linarith only [hv.1,hV],hv.2⟩) (artanh x)
    unfold Twin.stretch at hv
    rw [iteratedDeriv_succ,iteratedDeriv_one,Mix.dxx_tanh (hp.space t),
      tanh_artanh hx] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)


end PastFlow

end Attract

end PeriodicFronts
