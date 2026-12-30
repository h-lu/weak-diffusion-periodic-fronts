module
public import Solutions.GaugeWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Nontriviality on a fixed interior interval survives normalization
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

namespace Sample
variable {A₀ : Sample d}


open Barrier

def recoveryC (k L C : ℝ) := C+6*originC k + 4*sizeX (k/2) (driverC k L)

theorem recoveryC_pos (hk : 0 < k) (hL : 0 < L) (hC : 0 < C) : 0 < recoveryC k L C := by
  have := originC_pos hk
  have := sizeX_pos (half_pos hk) (driverC_pos hk hL)
  unfold recoveryC
  positivity

theorem ShapeBound.recover (hc : ShapeBound k K L C) (hC : 0 < C)
    (h : A₀.Estimated W k K L M) (hm : 0 < M) :
    Bounded A₀.cutoff (recoveryC k L C*M) A₀.variation := by
  have ha := originC_pos h.pos
  have hb := sizeX_pos (half_pos h.pos) (driverC_pos h.pos h.grad_pos)
  have he : C*M+6*(originC k*M) ≤ recoveryC k L C*M := by
    rw [recoveryC,add_mul,add_mul,mul_assoc 6]
    exact le_add_of_nonneg_right (by positivity)
  have hl := recoveryC_pos h.pos h.grad_pos hC
  intro t ht
  have hu := (hc h hm t ht).recover (g := A₀.variation.G t) (h.regular_space t) (h.origin ht)
  have hv (x : ℝ) (hx : x ∈ openLevels) :
      (C*M+6*(originC k*M))*cap weight x ≤ recoveryC k L C*M*√(B x) :=
    mul_le_mul he (outer hx) (positive _ hx).le (mul_pos hl hm).le
  have hw (x : ℝ) (hx : x ∈ openLevels) :=
    (hv x hx).trans (mul_le_of_le_one_right (mul_pos hl hm).le (sqrt_le_one.mpr (B_le_one _)))
  refine ⟨⟨(h.field ht).trans ?_,fun x hx => (hu.value x hx).trans (hv x hx)⟩,
    fun x hx => (hu.first x hx).trans (hw x hx),fun x hx => (hu.second x hx).trans (hw x hx)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (show 0 ≤ C+6*originC k by positivity))
    hm.le

theorem retention (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d : ℝ} {A : Sample d} {W : Window} {M : ℝ},
      A.Estimated W k K L M → ∃ t ≤ A.cutoff, ∃ x ∈ levels, k ≤ B x ∧ ¬Local (A.shape t) x δ := by
  obtain ⟨C,hC,hc⟩ := shape_bound hk hK hL
  let R := recoveryC k L C
  have hp : 0 < R := recoveryC_pos hk hL hC
  let δ := 1/(2*R)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro d A W M h
  by_contra! hn
  have he : A.Active k δ := fun t ht x hx hb => hn t ht x hx hb
  have hu : 1 ≤ R*δ := h.minimal _ (hc.recover hC (h.refine_bound he) hd)
  rw [show R*δ = 1/2 by unfold δ; field_simp] at hu
  norm_num at hu


end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
