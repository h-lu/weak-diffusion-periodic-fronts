module
public import Solutions.PastVanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The reflected difference has a uniform exponential tail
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

variable {A : Vector}

def skew (d : ℝ) (A : Vector) (t x : ℝ) := A.G t (d+x) - A.G t (d-x)

theorem tangent_symm (hn : FullProfile ε Φ n) (f : ℝ → ℝ) (t x : ℝ) :
    tangentG ε f n t (d-x) = tangentG ε f n t (d+x) := by
  have hd := slope_symmetric ((hn.space t).differentiable (by simp)) (hn.symm t) x
  rw [tangentG,tangentG,hd,hn.symm t x]
  ring

theorem cover_past (hT : 0 < T) (ht : t ≤ 0) : ∃ j : ℕ, j*T+t ∈ Icc 0 T := by
  have ha := Nat.le_ceil (-t/T)
  have hb := Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr ht) hT.le)
  have he := mul_lt_mul_of_pos_right hb hT
  rw [add_mul,div_mul_cancel₀ _ hT.ne',one_mul] at he
  exact ⟨⌈-t/T⌉₊,by linarith only [(div_le_iff₀ hT).mp ha],by linarith only [he]⟩

theorem History.skew_decay (h : History ε η ν T s Φ n A) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ t : ℝ, t ≤ 0 → ∀ x, |skew d A t x| ≤ C*exp (-(ν*|x|)) := by
  obtain ⟨C,hC,hb⟩ := h.aligned
  refine ⟨C+C,by positivity,fun t ht x => ?_⟩
  obtain ⟨j,hj⟩ := cover_past hT ht
  obtain ⟨b,hu⟩ := hb j
  have h₁ := (hu t hj).2 (d+x)
  have h₂ := (hu t hj).2 (d-x)
  rw [add_sub_cancel_left] at h₁
  rw [tangent_symm h.profile,show d-x-d = -x by ring,abs_neg] at h₂
  have he := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [sub_sub_sub_cancel_right,← add_mul] at he
  exact he

theorem History.skew_cont (h : History ε η ν T s Φ n A) :
    Continuous (Function.uncurry (skew d A)) :=
  (h.linear.mass.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
    (h.linear.mass.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))

end PastFlow

end Attract

end PeriodicFronts
