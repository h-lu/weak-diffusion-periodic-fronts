module
public import Solutions.StrongUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorption up to the first exit and a uniform small-time choice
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

theorem absorb (ht : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) (hf₀ : f 0 ≤ C)
    (hc : 0 ≤ C) (hs : C ≤ 1/4)
    (hu : ∀ t ∈ Ioc (0:ℝ) T, ∀ D : ℝ, 0 ≤ D → D ≤ 1 →
      (∀ r ∈ Ioo (0:ℝ) t, f r ≤ D) → f t ≤ C + D/2) :
    ∀ t ∈ Icc (0:ℝ) T, f t ≤ 2*C := by
  have hb : ∀ t ∈ Icc (0:ℝ) T, f t < 1 := by
    intro t ht'
    by_contra! h
    have hw : IsCompact {r ∈ Icc (0:ℝ) T | 1 ≤ f r} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hf)
        (fun _ h => h.1)
    obtain ⟨a,⟨ha,ha'⟩,hm⟩ := hw.exists_isMinOn ⟨t,ht',h⟩ continuousOn_id
    have h₀ : 0 < a := lt_of_le_of_ne ha.1 (fun h => by rw [← h] at ha'; linarith)
    have hp : ∀ r ∈ Ioo (0:ℝ) a, f r ≤ 1 := by
      intro r hr
      exact le_of_not_gt fun h =>
        hr.2.not_ge (hm (a := r) ⟨⟨hr.1.le,hr.2.le.trans ha.2⟩,h.le⟩)
    linarith only [ha',hs,hu a ⟨h₀,ha.2⟩ 1 zero_le_one le_rfl hp]
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hf
  intro t ht'
  refine (hm ht').trans ?_
  rcases le_total (f a) 0 with h|h
  · exact h.trans (by positivity)
  rcases ha.1.eq_or_lt with he|he
  · rw [← he]
    linarith
  have hh := hu a ⟨he,ha.2⟩ (f a) h (hb _ ha).le fun _ hr =>
    hm ⟨hr.1.le,hr.2.le.trans ha.2⟩
  linarith only [hh]

theorem short_cost (hε : 0 < ε) (hB : 0 < K) (ht : 0 < T) :
    ∃ τ ∈ Ioc (0:ℝ) T, ∀ t ∈ Ioc (0:ℝ) τ, 3*shortCost ε t*K ≤ 1/2 := by
  obtain ⟨τ,ha,hb,hc⟩ := short_sqrt (6*heatCost ε*K) ht
  have he := heatCost_pos hε
  refine ⟨τ,⟨ha,hb⟩,fun t ht => ?_⟩
  unfold shortCost
  linarith only [hc,mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.2)
    (show 0 ≤ 6*heatCost ε*K by positivity)]

end Strong

end Attract

end PeriodicFronts
