module
public import Solutions.PastSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One vanishing sequence of chains with a common limiting phase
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

structure Batch (d : ℝ) where
  chain : ℕ → Attract.Chain d
  width : ℕ → ℝ
  phase : ℕ → ℝ
  center : ℝ

namespace Batch
variable {B : Batch d}

def amp (B : Batch d) (i : ℕ) := (B.chain i).amp

structure Legal (B : Batch d) (ν T M : ℝ) (U : Evolution d) (Φ : ℝ → X d) : Prop where
  cost : 0 < M
  laws : ∀ i, (B.chain i).Legal ν T M (B.width i) i U Φ
  shrink : Tendsto B.width horizon (𝓝 0)
  repr : ∀ i, translates Φ ((B.chain i).phase 0) = translates Φ (B.phase i)
  center : Tendsto B.phase horizon (𝓝 B.center)

theorem extract (ho : Obstruction ν T U Φ) (ht : 0 < T) (hp : Function.Periodic Φ T) :
    ∃ B : Batch d, ∃ M, B.Legal ν T M U Φ := by
  obtain ⟨M,hM,h⟩ := ho
  let w : ℕ → ℝ := fun i => 1/((i:ℝ)+1)
  choose c hc using fun i => h i (w i) (by unfold w; positivity)
  have hp' : Function.Periodic (translates Φ) T := by
    intro s
    funext r
    unfold translates
    rw [add_right_comm,hp]
  choose θ hθ he using fun i => hp'.exists_mem_Ico₀ ht ((c i).phase 0)
  obtain ⟨s,_,hs⟩ := compact_limit (F := θ) isCompact_Icc
    (Eventually.of_forall fun i => Ico_subset_Icc_self (hθ i))
  exact ⟨⟨c,w,θ,s⟩,M,hM,hc,tendsto_one_div_add_atTop_nhds_zero_nat.mono_left horizon_le,
    he,hs⟩

theorem Legal.pos (h : B.Legal ν T M U Φ) (i : ℕ) : 0 < B.amp i := (h.laws i).pos

theorem Legal.small (h : B.Legal ν T M U Φ) : Tendsto B.amp horizon (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.shrink
    (fun i => (h.pos i).le) (fun i => (h.laws i).small)

theorem Legal.local (h : B.Legal ν T M U Φ) (j : ℕ) (hρ : 0 < ρ) :
    ∀ᶠ i in horizon, j ≤ i ∧
      dist ((B.chain i).state j) (Φ ((B.chain i).phase j)) ≤ ρ := by
  have hs := h.small.const_mul M
  rw [mul_zero] at hs
  filter_upwards [horizon_le (eventually_ge_atTop j),hs.eventually_lt_const hρ] with i hi hv
  exact ⟨hi,((h.laws i).close j hi).trans hv.le⟩

end Batch

end PastFlow

end Attract

end PeriodicFronts
