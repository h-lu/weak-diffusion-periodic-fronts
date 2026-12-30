module
public import Solutions.GaugeAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive rescaling preserves the raw equation, alignment and both parts of the clock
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


theorem fit_scale (h : P.Fits J C b t) (ha : 0 < a) : (P.scale a).Fits J (a*C) (a*b) t := by
  have he (x y : ℝ) : |a*x-a*b*y| = a*|x-b*y| := by
    rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos ha]
  refine ⟨?_,fun x hx => ?_⟩
  · simp only [Mode.scale,he]
    exact mul_le_mul_of_nonneg_left h.1 ha.le
  simp only [Mode.scale,he]
  rw [mul_assoc a C]
  exact mul_le_mul_of_nonneg_left (h.2 x hx) ha.le

theorem free_scale (h : P.Free s J) (ha : 0 < a) : (P.scale a).Free s J := by
  intro b hb
  have hu (x y : ℝ) (he : a*x=b*y) : x=b/a*y := by
    rw [div_mul_eq_mul_div,eq_div_iff ha.ne',mul_comm,he]
  apply h (b/a)
  intro t ht
  exact ⟨hu _ _ (hb t ht).1,fun x hx => hu _ _ ((hb t ht).2 x hx)⟩

theorem scale_problem (h : Problem H₀ W k K ε η s P) (ha : 0 < a) :
    Problem H₀ W k K ε η s (P.scale a) := by
  refine ⟨h.toReference,h.raw.scale a,?_,fun l => free_scale (h.free l) ha⟩
  intro L hL
  obtain ⟨C,hC,hc⟩ := h.windows L hL
  refine ⟨_,mul_pos ha hC,fun t ht => ?_⟩
  obtain ⟨b,hb⟩ := hc t ht
  exact ⟨a*b,fun u hu => fit_scale (hb u hu) ha⟩

theorem Clock.scale (h : Clock H₀ ε P f) (a : ℝ) :
    Clock H₀ ε (P.scale a) (fun t => a*f t) := by
  constructor
  · intro j t ht
    simp only [h.early j ht,riseTime,interpolate,endpoint,fieldTime,Mode.read,
      Mode.change,Mode.scale,div_eq_mul_inv]
    ring
  intro j t ht
  simp only [h.late j ht,fieldTime,Mode.scale,div_eq_mul_inv]
  ring

theorem Track.scale (h : Track H₀ W k K ε η s P f) (ha : 0 < a) :
    Track H₀ W k K ε η s (P.scale a) (fun t => a*f t) :=
  ⟨scale_problem h.toProblem ha,h.toClock.scale a⟩

theorem matched_scale (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) (a : ℝ) :
    matched H ε (P.scale a) (fun t => a*f t) = (matched H ε P f).scale a := by
  unfold matched Mode.scale Mode.change
  congr 1
  · ext
    ring
  ext
  ring


end Gauge

end PastFlow

end Attract

end PeriodicFronts
