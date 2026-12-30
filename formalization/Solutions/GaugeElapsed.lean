module
public import Solutions.GaugeUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The field variation weighted by elapsed time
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


theorem lag (ht : t ∈ Icc I.start a) (hl : t-I.start ≤ L) :
    |(t-I.start)*I.h t| ≤ (12000/m + 100*L)*η := by
  have hm := h.path.pos
  have he := h.path.relax
  have hL := (sub_nonneg.mpr ht.1).trans hl
  have hu := mul_le_mul_of_nonneg_left (h.path.h_upper ht) (sub_nonneg.mpr ht.1)
  have hp : 15 ≤ 12000/m := by
    rw [le_div_iff₀ hm]
    linarith only [h.path.small]
  rw [abs_le,add_mul]
  constructor
  · linarith only [h.path.elapsed_gap ht,mul_le_mul_of_nonneg_right hp he.le,
      mul_nonneg hL he.le]
  linarith only [hu,mul_le_mul_of_nonneg_right hl he.le,mul_le_mul_of_nonneg_right hp he.le,he]

theorem elapsed {E J : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (ht : t ∈ Icc I.start I.stop) (hl : t-I.start ≤ L)
    (hx : ∀ u ∈ Icc I.start a, |X u| ≤ E) (hz : ∀ u ∈ Icc I.start a, |Z u| ≤ D)
    (hr : ∀ u ∈ Ioo I.start a, |R u| ≤ J) :
    |(t-I.start)*X t| ≤ fieldLoss m L E J D η := by
  have he := h.path.relax
  have hm := h.path.pos
  rcases le_total a t with ht'|ht'
  · rw [h.zero ⟨ht',ht.2⟩,mul_zero,abs_zero]
    unfold fieldLoss
    positivity
  refine stay_abs (f := fun u => (u-I.start)*X u) ht.1
    ((continuous_id'.sub continuous_const).mul h.cx).continuousOn ?_ ?_
  · rw [sub_self,zero_mul,abs_zero]
    unfold fieldLoss
    positivity
  intro u hu hb
  have hs : u ∈ Ioo I.start a := ⟨hu.1,hu.2.trans_le ht'⟩
  have hv := Ioo_subset_Icc_self hs
  have hl' := (sub_le_sub hu.2.le (le_refl I.start)).trans hl
  let A := 5*η*X u+(u-I.start)*Z u+R u*((u-I.start)*I.h u)
  have ha : |A| ≤ fieldLoss m L E J D η := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul,abs_of_pos (by positivity : 0 < 5*η)]
        exact mul_le_mul_of_nonneg_left (hx u hv) (by positivity)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
      exact mul_le_mul hl' (hz u hv) (abs_nonneg _) hL
    rw [abs_mul]
    exact mul_le_mul (hr u hs) (h.lag hv hl') (abs_nonneg _) hJ
  have hd := damping_sign he (h.path.d_range hv).1 (ha.trans hb.le)
  refine ⟨_,?_,hd⟩
  refine (((hasDerivAt_id' u).sub_const I.start).fun_mul (h.dx hs)).congr_deriv ?_
  unfold A
  field_simp
  ring


end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
