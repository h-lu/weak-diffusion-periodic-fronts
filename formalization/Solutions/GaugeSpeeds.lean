module
public import Solutions.ModeSensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Nonvanishing denominators at both ends of every matching interval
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


abbrev land (H : Twin.Coupling d) (j : ℤ) := Icc (H.P.hit j) (H.a j)
abbrev post (H : Twin.Coupling d) (j : ℤ) := Icc (H.a j) (H.P.hit (j+1))

theorem time (h : Reference H₀ W k K ε η) (j : ℤ) :
    H₀.a j ∈ Ioo (H₀.P.hit j) (H₀.P.hit (j+1)) := (h.pair j).fst.time

theorem speed_field (h : Reference H₀ W k K ε η) (j : ℤ) (t : ℝ) :
    -(side j)*(neutral H₀ ε).e t = (H₀.left j).h t/(5*η) :=
  ((h.frame₁ j).dx_eq _ _).symm.trans (((h.pair j).fst.dx t).deriv)

theorem speed_read (h : Reference H₀ W k K ε η) (j : ℤ) (t : ℝ) :
    side j*(neutral H₀ ε).read H₀.P.z t = (H₀.left j).v t := by
  rw [← h.velocity]
  exact ((h.frame₁ j).dz_eq _ _).symm

theorem read_lower (h : Reference H₀ W k K ε η) (ht : t ∈ land H₀ j) :
    k/2 ≤ |(neutral H₀ ε).read H₀.P.z t| := by
  have hv := (h.pair j).fst.speed ht
  rw [← speed_read h] at hv
  have he := hv.trans (le_abs_self _)
  rwa [abs_mul,(h.orient j).abs_eq,one_mul] at he

theorem read_ne (h : Reference H₀ W k K ε η) (ht : t ∈ land H₀ j) :
    (neutral H₀ ε).read H₀.P.z t ≠ 0 :=
  abs_pos.mp ((half_pos h.pos).trans_le (read_lower h ht))

theorem field_ne (h : Reference H₀ W k K ε η) (ht : t ∈ post H₀ j) :
    (neutral H₀ ε).e t ≠ 0 := by
  have hh := div_pos ((h.pair j).fst.h_pos ht)
    (mul_pos (by norm_num : (0:ℝ) < 5) h.relax)
  rw [← speed_field h] at hh
  exact right_ne_zero_of_mul hh.ne'

theorem hit_ne (h : Reference H₀ W k K ε η) (j : ℤ) :
    (neutral H₀ ε).e (H₀.P.hit j) ≠ 0 := by
  have ha := field_ne h (j := j-1) (right_mem_Icc.mpr (time h (j-1)).2.le)
  rwa [sub_add_cancel] at ha

theorem switch_ne (h : Reference H₀ W k K ε η) (j : ℤ) :
    (neutral H₀ ε).e (H₀.a j) ≠ 0 :=
  field_ne h (j := j) (left_mem_Icc.mpr (time h j).2.le)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
