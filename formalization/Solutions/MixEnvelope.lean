module
public import Solutions.MixPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Choice of a uniform positive margin up to both singular ends
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

/-- The endpoint weight is a sum of powers. Its higher exponent can also
serve as the upper limit of the exponents in the integral argument. -/
structure Envelope (α k K : ℝ) where
  β : ℝ
  δ : ℝ
  γ : ℝ
  low : 0 < α
  gap : α < β
  high : β < 1
  double : β < 2*α
  elliptic : 0 < k
  order : k ≤ K
  small : 0 < δ
  decay : 0 < γ
  unit : γ ≤ 1
  integral : 4*γ ≤ (1-β)*α*k
  slow : 2*γ*(1+δ) ≤ δ*((1-β)*α*k)
  edge : ∀ x ∈ openLevels, 2*K*δ ≤ 4*k*B x + δ*((1-β)*α*k)*power α x

theorem choose_edge (ha : 0 < α) (hk : 0 < k) (hK : 0 < K) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ openLevels, 2*K*δ ≤ 4*k*B x + δ*C*power α x := by
  obtain ⟨b,hb,hh⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))).and
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr ha)).eventually
      (eventually_ge_atTop (2*K/C)))).exists
  change 0 < b at hb
  let δ := 2*k*b/K
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro x hx
  rcases le_total (B x) b with h|h
  · have hu : 2*K/C ≤ power α x := hh.trans
      (Real.rpow_le_rpow_of_nonpos (B_pos hx) h (neg_nonpos.mpr ha.le))
    have hp := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hu) hd.le
    linarith only [hp,mul_nonneg hk.le (B_pos hx).le]
  have hj : 2*K*δ = 4*k*b := by unfold δ; field_simp; ring
  rw [hj]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*k)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd.le hc.le) (power_pos α hx).le))

theorem envelope_exists (ha : α ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (ho : k ≤ K) :
    Nonempty (Envelope α k K) := by
  obtain ⟨β,hu,hv⟩ := exists_between (lt_min ha.2
    (show α < 2*α by linarith only [ha.1]))
  obtain ⟨hb,hd⟩ := lt_min_iff.mp hv
  let C := (1-β)*α*k
  have hc : 0 < C := mul_pos (mul_pos (sub_pos.mpr hb) ha.1) hk
  obtain ⟨δ,hδ,he⟩ := choose_edge ha.1 hk (hk.trans_le ho) hc
  let γ := min 1 (min (C/4) (δ*C/(2*(1+δ))))
  have hp : 0 < γ := by unfold γ; positivity
  have hs : γ ≤ min (C/4) (δ*C/(2*(1+δ))) := min_le_right _ _
  refine ⟨⟨β,δ,γ,ha.1,hu,hb,hd,hk,ho,hδ,hp,min_le_left _ _,?_,?_,he⟩⟩
  · change 4*γ ≤ C
    linarith only [hs.trans (min_le_left _ _)]
  change 2*γ*(1+δ) ≤ δ*C
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*(1+δ))).mp (hs.trans (min_le_right _ _))]

namespace Envelope
variable (R : Envelope α k K)
include R

theorem K_pos : 0 < K := R.elliptic.trans_le R.order
theorem exponent : α ∈ Ioo (0:ℝ) 1 := ⟨R.low,R.gap.trans R.high⟩
theorem β_pos : 0 < R.β := R.low.trans R.gap
theorem rate_pos : 0 < (1-R.β)*α*k :=
  mul_pos (mul_pos (sub_pos.mpr R.high) R.low) R.elliptic

end Envelope

end Mix

end PeriodicFronts
