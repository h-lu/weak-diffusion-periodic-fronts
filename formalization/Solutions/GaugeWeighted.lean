module
public import Solutions.GaugeUnwarp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted control of the full primitive by the active shape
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


open Barrier

theorem weighted_B : Weighted B 6 := by
  have h (x : ℝ) (hx : x ∈ openLevels) : |B x| ≤ cap weight x := by
    rw [abs_of_pos (B_pos hx)]
    exact inner hx
  constructor
  · intro x hx
    exact (h x hx).trans (le_mul_of_one_le_left (positive _ hx).le (by norm_num))
  · intro x hx
    rw [Mix.dx_B,abs_mul]
    apply mul_le_mul _ (h _ hx) (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_neg,abs_of_pos two_pos]
    linarith only [Mix.abs_level hx]
  intro x hx
  rw [Mix.dxx_B hx,abs_mul]
  apply mul_le_mul _ (h _ hx) (abs_nonneg _) (by norm_num)
  have hp := B_pos hx
  rw [abs_le]
  unfold B at hp ⊢
  constructor <;> linarith only [hp,sq_nonneg x]

theorem Weighted.recover (h : Weighted (strip g) C) (hg : Mix.Smooth g) (hu : |g 0| ≤ L) :
    Weighted g (C+6*L) := by
  have he (x a b : ℝ) (ha : |a-g 0*b| ≤ C*cap weight x) (hb : |b| ≤ 6*cap weight x) :
      |a| ≤ (C+6*L)*cap weight x := by
    have hh := abs_add_le (a-g 0*b) (g 0*b)
    rw [sub_add_cancel,abs_mul] at hh
    linarith only [hh,ha,mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu)]
  have hs : Mix.Smooth (fun x => g 0*B x) := contDiffOn_const.mul Mix.B_smooth
  constructor
  · exact fun x hx => he x _ _ (h.value x hx) (weighted_B.value x hx)
  · intro x hx
    have hh := h.first x hx
    unfold strip at hh
    rw [Mix.dx_sub hg hs hx,Mix.dx_scale Mix.B_smooth hx] at hh
    exact he x _ _ hh (weighted_B.first x hx)
  intro x hx
  have hh := h.second x hx
  unfold strip at hh
  rw [Mix.dxx_sub hg hs hx,Mix.dxx_scale Mix.B_smooth hx] at hh
  exact he x _ _ hh (weighted_B.second x hx)

namespace Sample

def ShapeBound (k K L C : ℝ) :=
  ∀ {d : ℝ} {A : Sample d} {W : Window} {M : ℝ}, A.Estimated W k K L M → 0 < M →
    ∀ t ≤ A.cutoff, Weighted (A.shape t) (C*M)

theorem shape_bound (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ShapeBound k K L C := by
  obtain ⟨C,hc,h⟩ := first_three hk hK hL
  refine ⟨19*C,by positivity,?_⟩
  intro d A W M ha hm t ht
  rw [mul_assoc]
  exact unwarp (ha.shape_smooth t) (h ha hm t ht)

end Sample


end Gauge

end PastFlow

end Attract

end PeriodicFronts
