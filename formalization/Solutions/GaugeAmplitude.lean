module
public import Solutions.GaugeZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The least common bound is attained and strictly positive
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


def amplitude (l : ℝ) (P : Mode) := sInf {C | Bounded l C P}

namespace Bounded

theorem nonnegative (h : Bounded l C P) : 0 ≤ C :=
  (abs_nonneg _).trans (h _ le_rfl).field

theorem lower (h : Bounded l C P) : amplitude l P ≤ C :=
  csInf_le (show BddBelow {D | Bounded l D P} from ⟨0,fun _ hu => nonnegative hu⟩) h

theorem attained (h : Bounded l C P) : Bounded l (amplitude l P) P := by
  have hs : {C | Bounded l C P}.Nonempty := ⟨C,h⟩
  intro t ht
  refine ⟨⟨le_csInf hs (fun _ hu => (hu t ht).field),fun x hx => ?_⟩,
    fun x hx => le_csInf hs (fun _ hu => (hu t ht).first _ hx),
    fun x hx => le_csInf hs (fun _ hu => (hu t ht).second _ hx)⟩
  have hb := sqrt_pos.mpr (B_pos hx)
  rw [← div_le_iff₀ hb]
  exact le_csInf hs (fun _ hu => (div_le_iff₀ hb).mpr ((hu t ht).mass x hx))

theorem scale (h : Bounded l C P) (hr : ∀ t, Mix.Smooth (P.G t)) (ha : 0 < a) :
    Bounded l (a*C) (P.scale a) := by
  intro t ht
  have hh := h _ ht
  refine ⟨⟨?_,fun x hx => ?_⟩,fun x hx => ?_,fun x hx => ?_⟩
  · simp only [Mode.scale,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hh.field ha.le
  · simp only [Mode.scale,abs_mul,abs_of_pos ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.mass x hx) ha.le
  · simp only [Mode.scale,Mix.dx_scale (hr t) hx,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hh.first x hx) ha.le
  simp only [Mode.scale,Mix.dxx_scale (hr t) hx,abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (hh.second x hx) ha.le

end Bounded

theorem Track.amplitude_pos (h : Track H₀ W k K ε η s P f) (hs : H₀.P.hit j ≤ s) :
    0 < amplitude (H₀.P.hit j) (matched H₀ ε P f) := by
  obtain ⟨_,_,hb⟩ := h.bounded hs
  have ha := hb.attained
  exact ha.nonnegative.lt_of_ne (by intro he; rw [← he] at ha; exact h.nonzero hs ha)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
