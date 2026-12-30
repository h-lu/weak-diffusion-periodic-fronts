module
public import Solutions.StrongLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Restarting the strong estimate up to any fixed finite time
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

def LocalLip (U : Evolution d) (Φ : ℝ → X d) (T : ℝ) :=
  ∃ L > (0:ℝ), ∃ ρ > (0:ℝ), SegmentLipschitz U Φ T L ρ

theorem LocalLip.restrict (h : LocalLip U Φ T) (ha : a ≤ T) : LocalLip U Φ a := by
  obtain ⟨L,hl,ρ,hr,hh⟩ := h
  exact ⟨L,hl,ρ,hr,fun p s hp t ht => hh p s hp t (Icc_subset_Icc_right ha ht)⟩

theorem LocalLip.join (h : LocalLip U Φ T) (h' : LocalLip U Φ τ) (hf : Flow ε η U)
    (ht : 0 ≤ T) : LocalLip U Φ (T+τ) := by
  obtain ⟨L,hl,ρ,hr,hh⟩ := h
  obtain ⟨K,hk,δ,hd,hi⟩ := h'
  let C := max L (K*L)
  refine ⟨C,hl.trans_le (le_max_left _ _),min ρ (δ/L),by positivity,?_⟩
  intro p s hp t hu
  have hb := hh p s (hp.trans (min_le_left _ _))
  rcases le_total t T with he|he
  · exact (hb t ⟨hu.1,he⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hj := hb T (right_mem_Icc.mpr ht)
  have hj' : L*dist p (Φ s) ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hl).mp (hp.trans (min_le_right _ _))
  have hv : t-T ∈ Icc (0:ℝ) τ := ⟨sub_nonneg.mpr he,by linarith only [hu.2]⟩
  have hs := hi _ _ (hj.trans hj') (t-T) hv
  rw [follows hf p T (t-T) ht hv.1,add_assoc s T (t-T),add_sub_cancel] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left hj hk.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem LocalLip.extend (h : LocalLip U Φ τ) (hf : Flow ε η U) (ht : 0 < τ) (T : ℝ) :
    LocalLip U Φ T := by
  obtain ⟨N,hN⟩ := exists_nat_gt (T/τ)
  refine LocalLip.restrict (T := N*τ) ?_ ((div_lt_iff₀ ht).mp hN).le
  clear hN
  induction N with
  | zero => simp only [Nat.cast_zero,zero_mul]; exact h.restrict ht.le
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.join h hf (by positivity)

theorem segment_lip (c : ProfileControl ε ν M K Φ n) (hc : RegularPeriodic ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (hν : 0 < ν) (T : ℝ) :
    LocalLip (evolveX hε hη) Φ T := by
  obtain ⟨B,hB,hb⟩ := flux_bound c hν
  obtain ⟨τ,hτ,hl⟩ := segment_short hc hε hη hb hB one_pos
  exact LocalLip.extend hl (physical_flow d hε hη) hτ.1 T

end Strong

end Attract

end PeriodicFronts
