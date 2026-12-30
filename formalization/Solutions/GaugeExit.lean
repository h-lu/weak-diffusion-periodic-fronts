module
public import Solutions.GaugeEarly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine comparison gives an order η reading at the switch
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

namespace LinearLeg
variable {X Z V R : ℝ → ℝ} {i N : ℝ} (h : LinearLeg m C M η ρ I a b c X Z V R)
include h

theorem line_at_exit (hi : |i| = 1)
    (he : i*Z a = |Z a|) :
    line m C (full I Z a M) |Z a| η 1 ≤ 0 := by
  obtain ⟨s,ht,ht'⟩ := h.path.midpoint
  let g := fun t => line m C (full I Z a M) |Z a| η (I.phase a t)
  let y := fun t => i*X t
  have hm := h.path.pos
  have hC := h.const_pos
  have hη := h.path.relax
  have hg (t : ℝ) := line_deriv m C (full I Z a M) |Z a| η
    (h.path.dphase t)
  have hc : ContinuousOn y (Icc s a) := continuousOn_const.mul
    (h.cx.continuousOn)
  have ha : g s ≤ y s := by
    have hx := h.x_early (Ioo_subset_Icc_self ht)
    have hh : |y s| ≤ sizeX m C*full I Z a M := by
      unfold y
      rw [abs_mul,hi,one_mul]
      exact hx
    unfold g
    rw [ht']
    exact (line_half hm hC hη h.full_nn h.exit_le).trans (abs_le.mp hh).1
  have hend : y a = 0 := by
    unfold y
    rw [h.finish,mul_zero]
  suffices g a ≤ y a by simpa only [hend,g,h.path.phase_end] using this
  refine under ht.2.le (f := g) (fun t _ => (hg t).continuousAt.continuousWithinAt) hc ha ?_
  intro t hu hx
  have hj : t ∈ Ioo I.start a := ⟨ht.1.trans hu.1,hu.2⟩
  have hk := Ioo_subset_Icc_self hj
  have hl : 1/2 ≤ I.phase a t :=
    ht'.symm.trans_le (h.path.phase_inc.monotoneOn (Ioo_subset_Icc_self ht) hk hu.1.le)
  refine ⟨_,_,hg t,(h.dx hj).const_mul i,?_⟩
  have hh := line_rate hm hC hη h.full_nn (abs_nonneg (Z a))
    (h.path.phase_range hk).2 (h.path.d_range hk) hx.le (h.z_tilt hk hi he)
    (h.late_error hj hl hi) (h.path.phase_rate hk)
  apply hh.trans
  unfold y
  exact le_of_eq (by ring)

theorem exit_provisional :
    |Z a| ≤ exitC m C * η * full I Z a M := by
  obtain ⟨i,hi,he⟩ := Passage.orient (Z a)
  have hh := h.line_at_exit hi he
  unfold line at hh
  unfold exitC
  linarith only [hh]

theorem absorb :
    full I Z a M ≤ 2*base I Z M := by
  have he := h.exit_provisional.trans (mul_le_mul_of_nonneg_right h.cond.small_exit h.full_nn)
  unfold full at he
  unfold full base
  linarith only [he]

theorem exit_bound :
    |Z a| ≤ 2*exitC m C*η*base I Z M := by
  have hp := mul_pos (exitC_pos h.path.pos h.const_pos) h.path.relax
  apply h.exit_provisional.trans
  linarith only [mul_le_mul_of_nonneg_left h.absorb hp.le]

end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
