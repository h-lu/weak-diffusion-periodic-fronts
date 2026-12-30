module
public import Solutions.GaugeBounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A vanishing matched mode would have constant time correction on the whole past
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


theorem zero_deriv (hg : ∀ u ≤ t, g u = 0) (hd : HasDerivWithinAt g v (Iic t) t) : v = 0 :=
  (uniqueDiffWithinAt_Iic t).eq_deriv _ hd
    ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_mem
      (fun u hu => hg u hu) self_mem_Iic)

theorem zero_field (hb : Bounded l 0 P) (ht : t ≤ l) : P.e t = 0 :=
  abs_nonpos_iff.mp (hb _ ht).field

theorem zero_mass (hb : Bounded l 0 P) (ht : t ≤ l) : EqOn (P.G t) (fun _ => 0) openLevels :=
  fun x hx => abs_nonpos_iff.mp ((hb _ ht).mass x hx |>.trans_eq (zero_mul _))

theorem zero_speed (hb : Bounded l 0 P) (ht : t ≤ l) (hz : Z t ∈ openLevels) :
    P.speed ε Q Z t = 0 := by
  have he := (zero_mass hb ht).deriv isOpen_Ioo
  rw [Mode.speed,(he.deriv isOpen_Ioo) hz,he hz,zero_field hb ht]
  simp

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem rate_zero (hl : l ≤ s) (hb : Bounded l 0 (matched H₀ ε P f)) (ht : t ≤ l) :
    rate f t = 0 := by
  have hh (u : ℝ) (hu : u ≤ l) : (matched H₀ ε P f).read H₀.P.z u = 0 :=
    zero_mass hb hu (h.level u)
  have he := zero_deriv (g := (matched H₀ ε P f).e)
    (fun u hu => zero_field hb (hu.trans ht))
    (h.raw.field_left (h.law s) (h.deriv_left t) (ht.trans hl))
  have hg := zero_deriv (g := (matched H₀ ε P f).read H₀.P.z)
    (fun u hu => hh u (hu.trans ht))
    (h.raw.read_left (h.law s) (h.deriv_left t) (h.level t)
      (h.level_smooth.differentiable (by simp) t))
  unfold matched at hh hb
  rw [zero_field hb ht,hh t ht,mul_zero,sub_zero,mul_zero,zero_add] at he
  rw [zero_speed hb ht (h.level t),zero_add] at hg
  by_contra hn
  obtain ⟨m,M,hm,hv⟩ := h.speed
  have hi := (hm.trans_le (hv t).1)
  have hu : (neutral H₀ ε).G t (H₀.P.z t) = 0 := (mul_eq_zero.mp hg).resolve_left hn
  rw [(mul_eq_zero.mp he).resolve_left hn,hu,abs_zero,add_zero] at hi
  exact lt_irrefl _ hi

theorem nonzero (hl : l ≤ s) : ¬ Bounded l 0 (matched H₀ ε P f) := by
  intro hb
  apply h.free l (-f l)
  intro t ht
  have hh : f l = f t := by
    have he := h.fundamental (g := fun _ => 0) ht h.continuous.continuousOn
      (fun u hu hr => ordinary_of_left
        (by simpa only [h.rate_zero hl hb hu.2.le] using h.deriv_left u)
        ((h.smooth hr).differentiableAt (by simp))) integrableOn_zero
    rw [integral_zero] at he
    exact sub_eq_zero.mp he.symm
  rw [hh]
  have he := zero_field hb ht
  have hg := zero_mass hb ht
  simp only [matched,Mode.change] at he hg
  refine ⟨by rw [neg_mul]; linarith only [he],fun x hx => ?_⟩
  rw [neg_mul]
  have hz : P.G t x + f t*(neutral H₀ ε).G t x = 0 := hg hx
  linarith only [hz]

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts
