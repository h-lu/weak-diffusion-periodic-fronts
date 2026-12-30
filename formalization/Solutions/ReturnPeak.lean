module
public import Solutions.ReturnRephase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A first violation at integer times with a small physical starting state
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

def mismatch (T : ℝ) (Y Φ : ℝ → X d) (θ : ℕ → ℝ) (j : ℕ) :=
  dist (Samples Y T j) (Φ (θ j))

def barrier (ν γ T C : ℝ) (Y Φ : ℝ → X d) (θ : ℕ → ℝ) (j : ℕ) :=
  C * envelope ν γ (j*T) (Y 0) (Φ (θ 0))

structure Peak (ν γ T C L δ : ℝ) (U : Evolution d) (Φ Y : ℝ → X d)
    (θ : ℕ → ℝ) (N : ℕ) : Prop where
  pos : 0 < γ
  scale : 1 ≤ C
  follows : Follows U Y
  actual : Y = U (base (Y 0))
  nearest : Nearest T L (θ 0) Y Φ θ
  small : C * dist (Y 0) (Φ (θ 0)) ≤ δ
  stop : 0 < N
  prior : ∀ j < N, mismatch T Y Φ θ j ≤ barrier ν γ T C Y Φ θ j
  last : barrier ν γ T C Y Φ θ N < mismatch T Y Φ θ N

theorem Flight.first (f : Flight ν T κ K ρ U Φ) (hf : Flow ε η U)
    {W : Window} (hp : FirstReturn W ε η Φ T) (hl : 0 < L) (hr : Rephase L Φ)
    (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) (hm : γ*T < κ) (hb : ¬ OrbitBounds U Φ) :
    ∃ Y θ N, Peak ν γ T C L δ U Φ Y θ N := by
  classical
  have hC := zero_lt_one.trans_le hc
  have he : ¬Discrete ν γ T C (δ/C) U Φ :=
    fun he => hb (f.of_discrete hf hp.1.1 hl hr hc hg (div_pos hd hC) hm he)
  unfold Discrete at he
  push Not at he
  obtain ⟨s,p,hp',hh⟩ := he
  let Y := U (base p)
  let N := Nat.find hh
  obtain ⟨θ,h⟩ := hr.choose T s Y
  have h₀ : Y 0 = p := ((hf.1 (base p)).1.2.2 p rfl).1
  have hn : C*envelope ν γ (N*T) p (Φ s) < distZero (Samples Y T N) Φ := Nat.find_spec hh
  have hN : 0 < N := by
    by_contra! hu
    have hz := Nat.eq_zero_of_le_zero hu
    rw [hz,Samples,Nat.cast_zero,zero_mul,h₀,envelope_initial f.pos.le] at hn
    exact hn.not_ge ((distZero_le _ _ _).trans (le_mul_of_one_le_left dist_nonneg hc))
  refine ⟨Y,θ,N,hg,hc,follows hf p,by rw [h₀],by rw [h.start]; exact h,?_,hN,?_,?_⟩
  · rw [h₀,h.start,mul_comm]
    exact (le_div_iff₀ hC).mp hp'
  · intro j hj
    rw [barrier,h.start,h₀,mismatch]
    cases j with
    | zero =>
      rw [h.start,Samples,Nat.cast_zero,zero_mul,h₀,envelope_initial f.pos.le]
      exact le_mul_of_one_le_left dist_nonneg hc
    | succ i =>
      rw [h.best i]
      exact le_of_not_gt (Nat.find_min hh hj)
  rw [barrier,h.start,h₀]
  exact hn.trans_le (distZero_le _ _ _)

end Attract

end PeriodicFronts
