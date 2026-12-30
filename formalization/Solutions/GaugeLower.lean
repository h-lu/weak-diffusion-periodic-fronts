module
public import Solutions.GaugeDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform lower bound for the magnitude of the field speed after landing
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


def floorV (k : ℝ) := tailMin (k/2)/10

theorem floorV_pos (hk : 0 < k) : 0 < floorV k :=
  div_pos (tailMin_pos (half_pos hk)) (by norm_num)

theorem field_lower (h : Reference H₀ W k K ε η) (ht : t ∈ post H₀ j) :
    floorV k ≤ |(neutral H₀ ε).e t| := by
  have ha := (h.pair j).fst
  have hp := h.cond.scale
  have hh : lo (k/2)*η/2 ≤ (H₀.left j).h t ∨
      tailMin (k/2)*(root η)^2 ≤ (H₀.left j).h t := by
    rcases le_total t (H₀.b j) with hu|hu
    · exact Or.inl (ha.approach_size hp ⟨ht.1,hu⟩).1
    exact Or.inr (ha.after_size hp ⟨hu,ht.2⟩)
  have he : floorV k ≤ (H₀.left j).h t/(5*η) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) h.relax),floorV]
    rcases hh with he|he
    · have hi : tailMin (k/2) ≤ lo (k/2) := min_le_left _ _
      linarith only [he,mul_le_mul_of_nonneg_right hi h.relax.le]
    have hi := tailMin_pos (half_pos h.pos)
    linarith only [he,mul_le_mul_of_nonneg_left hp.sq_le hi.le,mul_pos hi h.relax]
  rw [← speed_field h] at he
  have hu := he.trans (le_abs_self _)
  rwa [abs_mul,(h.orient j).neg_abs,one_mul] at hu

theorem start_lower (h : Reference H₀ W k K ε η) (j : ℤ) :
    floorV k ≤ |(neutral H₀ ε).e (H₀.P.hit j)| := by
  have ht := field_lower h (j := j-1) (right_mem_Icc.mpr (time h (j-1)).2.le)
  rwa [sub_add_cancel] at ht

theorem interpolation_bound (hi : Incoming m η I a) (ht : t ∈ Icc I.start a)
    (hu : |u| ≤ C) (hv : |v| ≤ C) : |interpolate I a u v t| ≤ C := by
  have hh := hi.phase_range ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hh.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hh.2))
    (mul_le_mul_of_nonneg_left hv hh.1)).trans_eq (by ring)

theorem change_gap (hp : |P.e t| ≤ C) (hj : k ≤ |J.e t|) (hk : 0 < k)
    (he : (P.change J f).e t = 0) : |f t| ≤ C/k := by
  have hh : f t*J.e t = -P.e t := by
    change P.e t + f t*J.e t = 0 at he
    linarith
  rw [le_div_iff₀ hk]
  apply (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans
  rwa [← abs_mul,hh,abs_neg]


end Gauge

end PastFlow

end Attract

end PeriodicFronts
