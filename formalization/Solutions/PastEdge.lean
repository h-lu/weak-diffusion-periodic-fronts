module
public import Solutions.PastSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential localization of the primitive gives a square root at both endpoints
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

def Width (d ν k : ℝ) (n : ST) :=
  ∀ t x : ℝ, 0 ≤ x → k*exp (-2*ν*x) ≤ 1-n t (d+x)

theorem width_of_tail {C : ℕ → ℝ} (hp : FullProfile ε Φ n)
    (ht : TailProfile ε ν k K C Φ) : Width d ν k n := by
  obtain ⟨m,hm,_,hh⟩ := ht
  intro t x hx
  obtain ⟨_,_,_,he,_⟩ := hh t
  have h := hm.2.2.2.2 t (mem_univ _)
  have hn : n t = m t := Measure.eq_of_ae_eq ((hp.version t).trans h.1.symm)
    (hp.space t).continuous h.2.1.continuous
  rw [hn]
  exact (he _ hx).1.1

theorem Width.level_nn (h : Width d ν k n) (hn : FullProfile ε Φ n)
    (t : ℝ) (hy : y ∈ levels) :
    k*exp (-2*ν*quantile d n t y) ≤ B y := by
  have hw := h t _ (hn.quantile_nn t hy)
  have ht : n t (d+quantile d n t y) = (1+y)/2 := density_point hn t (levels_open hy)
  rw [ht] at hw
  unfold B
  nlinarith only [hw,hy.1,hy.2,mul_nonneg hy.1 (sub_nonneg.mpr hy.2.le)]

theorem Width.level (h : Width d ν k n) (hn : FullProfile ε Φ n)
    (hk : 0 < k) (t : ℝ) (hy : y ∈ openLevels) :
    exp (-(ν*|pointAt d n t y-d|)) ≤ (1/√k)*√(B y) := by
  have hv : k*exp (-2*ν*|pointAt d n t y-d|) ≤ B y := by
    rw [pointAt,add_sub_cancel_left]
    rcases le_total 0 y with hl|hl
    · have hy' : y ∈ levels := ⟨hl,hy.2⟩
      rw [abs_of_nonneg (hn.quantile_nn t hy')]
      exact h.level_nn hn _ hy'
    have hy' : -y ∈ levels := ⟨neg_nonneg.mpr hl,by linarith only [hy.1]⟩
    have hh := h.level_nn hn t hy'
    rw [hn.quantile_odd t hy,B,neg_sq] at hh
    have he := hn.quantile_nn t hy'
    rw [hn.quantile_odd t hy] at he
    rw [abs_of_nonpos (neg_nonneg.mp he)]
    exact hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (sqrt_pos.mpr hk)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_sqrt hk.le,sq_sqrt (B_pos hy).le,sq,← exp_add,mul_comm _ k]
  rw [show ∀ z : ℝ, -(ν*z)+ -(ν*z) = -2*ν*z by intros; ring]
  exact hv

end PastFlow

end Attract

end PeriodicFronts
