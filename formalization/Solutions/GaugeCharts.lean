module
public import Solutions.GaugeEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Oriented variations of the field and the observation on a passage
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


def horizontal (σ : ℝ) (P : Mode) (t : ℝ) := -σ*P.e t
def height (σ : ℝ) (P : Mode) (Z : ℝ → ℝ) (t : ℝ) := σ*P.read Z t
def velocity (σ : ℝ) (P : Mode) (ε : ℝ) (Q : Positions) (Z : ℝ → ℝ) (t : ℝ) :=
  σ*P.speed ε Q Z t

def Xv (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) (j : ℤ) :=
  horizontal (side j) (matched H ε P f)
def Zv (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) (j : ℤ) :=
  height (side j) (matched H ε P f) H.P.z
def Vv (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) (j : ℤ) :=
  velocity (side j) (matched H ε P f) ε H.P.Q H.P.z

theorem orient_deriv {D : Leg d} (h : Side σ) (t : ℝ) :
    deriv PeriodicFronts.R (electric D.Y t) = -Passage.D ((arc σ D).x t) := by
  rw [(R_deriv _).deriv]
  rcases h with rfl|rfl <;> simp only [Passage.D,arc] <;> ring

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem horizontal_left (j : ℤ) (ht : t ≤ s) :
    HasDerivWithinAt (Xv H₀ ε P f j)
      ((Zv H₀ ε P f j t - Passage.D ((H₀.left j).x t)*Xv H₀ ε P f j t +
        rate f t*(H₀.left j).h t)/(5*η)) (Iic t) t := by
  have hd := h.raw.field_left (h.law s) (h.deriv_left t) ht
  refine (hd.const_mul (-side j)).congr_deriv ?_
  have he : deriv PeriodicFronts.R (electric H₀.P.Y t) = -Passage.D ((H₀.left j).x t) :=
    orient_deriv (D := H₀.P.leg j) (h.orient j) t
  rw [he]
  have hg := speed_field h.toReference j t
  have hv := h.relax
  rw [eq_div_iff (by positivity)] at hg
  simp only [beta,Zv,Xv,horizontal,height,matched]
  rw [← hg]
  field_simp
  ring

theorem height_left (j : ℤ) (t : ℝ) :
    HasDerivWithinAt (Zv H₀ ε P f j) (Vv H₀ ε P f j t + rate f t*(H₀.left j).v t)
      (Iic t) t := by
  have hv := h.raw.read_left (h.law s) (h.deriv_left t)
    (h.level t) (h.level_smooth.differentiable (by simp) t)
  refine (hv.const_mul (side j)).congr_deriv ?_
  rw [← speed_read h.toReference]
  unfold Vv velocity matched
  ring

theorem read_cont : Continuous ((matched H₀ ε P f).read H₀.P.z) :=
  (h.raw.read_smooth h.toReference).continuous.add
    (h.continuous.mul ((h.law s).read_smooth h.toReference).continuous)

theorem field_cont : Continuous (matched H₀ ε P f).e :=
  h.raw.field.continuous.add (h.continuous.mul (h.law s).field.continuous)

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts
