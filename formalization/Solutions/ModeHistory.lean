module
public import Solutions.ModeSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Phase bounds and transversality on all open levels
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


theorem History.mode_aligned (h : History ε η ν T s Φ n A) (hw : Width d ν k n)
    (hk : 0 < k) :
    (onLevels d s n A).Aligned T s (tangent ε (electric Φ) (quantile d n)) := by
  obtain ⟨C,hC,hh⟩ := h.aligned
  refine ⟨C+C*(1/√k),by positivity,fun j => ?_⟩
  obtain ⟨b,hb⟩ := hh j
  refine ⟨b,fun t ht => ?_⟩
  obtain ⟨he,hg⟩ := hb _ ht
  rw [show s+(t-s) = t by ring] at he hg
  refine ⟨he.trans (le_add_of_nonneg_right (by positivity)),fun y hy => ?_⟩
  rw [← tangent_point h.profile t hy]
  refine (hg _).trans ((mul_le_mul_of_nonneg_left (hw.level h.profile hk t hy) hC.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (sqrt_nonneg _)

theorem History.free (h : History ε η ν T s Φ n A) :
    (onLevels d s n A).Free s (tangent ε (electric Φ) (quantile d n)) := by
  intro b hb
  apply h.transverse b
  intro t ht
  obtain ⟨he,hg⟩ := hb (s+t) (by linarith)
  have hst : s+t-s=t := by ring
  simp only [onLevels,hst] at he hg
  refine ⟨he,fun x => ?_⟩
  have hh := hg _ (h.profile.level_mem (s+t) (x-d))
  rw [← tangent_point h.profile (s+t) (h.profile.level_mem _ _),pointAt,
    h.profile.quantile_level,add_sub_cancel] at hh
  exact hh

structure Variation (ε η T s : ℝ) (Φ : ℝ → X d) (n : ST) (P : Mode) : Prop where
  profile : FullProfile ε Φ n
  law : P.Equation ε η s (electric Φ) (quantile d n) (crossLevel d n)
  bounded : P.Aligned T s (tangent ε (electric Φ) (quantile d n))
  free : P.Free s (tangent ε (electric Φ) (quantile d n))

theorem variation_of_obstruction {C : ℕ → ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hp : FirstReturn W ε η Φ T) (hv : Equipped ε η Φ T)
    (hk : 0 < k) (ht : TailProfile ε (edgeRate ε Φ T) k K C Φ)
    (ho : Obstruction (edgeRate ε Φ T) T (evolveX hε hη) Φ) :
    ∃ s n P, Variation ε η T s Φ n P := by
  obtain ⟨s,n,A,h⟩ := smooth_of_obstruction hε hη hp hv ho
  exact ⟨s,n,_,h.profile,h.equation hε hp.1.1 hp.2.2.1.1,
    h.mode_aligned (width_of_tail h.profile ht) hk,h.free⟩


end PastFlow

end Attract

end PeriodicFronts
