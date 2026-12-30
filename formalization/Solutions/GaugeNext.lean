module
public import Solutions.GaugeFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reading and clock bounds beyond the fold and at the next arrival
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

theorem rate_post (ht : t ∈ Ioo b I.stop) (hi : |i| = 1) (hz : 0 < i*Z t) :
    ∃ v, HasDerivAt Z v t ∧ i*v ≤ (C+10240)*(|Z t|+M) := by
  have hj : t ∈ Ioo a I.stop := ⟨h.path.fold_time.1.trans ht.1,ht.2⟩
  have hk := Ioo_subset_Icc_self hj
  refine ⟨_,h.dz hj,after_rate hi hz h.error_nn (h.driver_same hk)
    (h.path.h_pos hk) (h.path.boundedV _) ?_⟩
  rcases le_total t c with hu|hu
  · exact Or.inl (h.path.pos.le.trans (h.path.ascend _ (h.path.range ⟨hj.1.le,hu⟩).2))
  exact Or.inr (h.path.fast _ ⟨hu,ht.2.le⟩)

theorem post_cont : ContinuousOn Z (Icc b I.stop) :=
  h.cz.continuousOn

theorem gain_post (ht : t ∈ Icc b I.stop) (hn : 0 ≤ N)
    (hh : ∀ s ∈ Icc b I.stop, |Z s| ≤ N) :
    |Z t| ≤ |Z b|+afterC m C*ρ^2*(N+M) := by
  have hC := h.const_pos
  have hM := h.error_nn
  have hp : 0 ≤ (C+10240)*(N+M) := by positivity
  apply le_trans (abs_increment ht.1 (h.post_cont.mono (Icc_subset_Icc_right ht.2)) hp ?_)
  · have he : t-b ≤ periodC m*ρ^2 := (show t-b ≤ I.stop-b by linarith only [ht.2]).trans
      (h.path.duration_after h.cond.scale)
    unfold afterC
    linarith only [mul_le_mul_of_nonneg_left he hp]
  intro s hs i hi hz
  have hj : s ∈ Ioo b I.stop := ⟨hs.1,hs.2.trans_le ht.2⟩
  obtain ⟨v,hv,hv'⟩ := h.rate_post hj hi hz
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hh _ (Ioo_subset_Icc_self hj)) le_rfl) (by positivity))⟩

theorem z_post (ht : t ∈ Icc b I.stop) :
    |Z t| ≤ nextC m C*ρ^2*base I Z M := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.b_stop.le)
    h.post_cont.abs
  have hn := abs_nonneg (Z s)
  have hh := h.gain_post hs hn (fun _ hu => hmax hu)
  have he := h.z_quadratic (right_mem_Icc.mpr h.path.fold_time.1.le)
  have hd := mul_le_mul_of_nonneg_right h.cond.depart hn
  have hm := h.path.pos
  have hC := h.const_pos
  have hM := mul_le_mul_of_nonneg_left h.err_le
    (mul_nonneg (afterC_pos hm hC).le (sq_nonneg ρ))
  apply (show |Z t| ≤ |Z s| from hmax ht).trans
  unfold nextC
  linarith only [hh,he,hd,hM]

theorem next : |Z I.stop| ≤ nextC m C*ρ^2*base I Z M := h.z_post (right_mem_Icc.mpr h.b_stop.le)

theorem rate_out (ht : t ∈ Icc b I.stop) (hi : t ∈ Ioc a I.stop) :
    |R t| ≤ postC m C*base I Z M := by
  have hp := h.path.h_pos (Ioc_subset_Icc_self hi)
  have hm := h.path.pos
  have hC := h.const_pos
  have hh := h.path.after_size h.cond.scale ht
  rw [h.late hi,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  have hs := mul_nonneg (postC_pos hm hC).le h.base_nn
  apply (h.z_post ht).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hs)
  have := tailMin_pos hm
  unfold postC
  exact le_of_eq (by field_simp)

end LinearLeg

end Gauge

end PastFlow

end Attract

end PeriodicFronts
