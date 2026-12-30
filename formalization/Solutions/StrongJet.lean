module
public import Solutions.StrongOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Classical second derivatives as estimates in the physical metric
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

structure JetBounds (f : ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  zero : Bound₂ f C
  one : Bound₂ (deriv f) C
  two : Bound₂ (deriv (deriv f)) C

theorem JetBounds.nn (h : JetBounds f C) : 0 ≤ C := h.zero.nn

theorem JetBounds.weaken (h : JetBounds f C) (he : C ≤ K) : JetBounds f K :=
  ⟨h.smooth,h.zero.weaken he,h.one.weaken he,h.two.weaken he⟩

theorem JetBounds.orders (h : JetBounds f C) : Orders f C := by
  have h₁ : ContDiff ℝ 1 (deriv f) := h.smooth.deriv'
  have ha := slideDerivative_of_deriv (fun x => (h.smooth.differentiable (by norm_num) x).hasDerivAt)
    h₁.continuous h.one.1
  have hb := slideDerivative_of_deriv (fun x => (h₁.differentiable (by norm_num) x).hasDerivAt)
    (h₁.continuous_deriv (by norm_num)) h.two.1
  intro r hr j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [diffN_zero,pow_zero,mul_one]
    exact h.zero
  · rw [diffN_one,pow_one]
    exact (ha.inc_bound hr).weaken (mul_le_mul_of_nonneg_right h.one.2 hr.le)
  exact (ha.double_bound hb hr).weaken (mul_le_mul_of_nonneg_right h.two.2 (sq_nonneg _))

theorem JetBounds.point (h : JetBounds f C) (x : ℝ) : |f x| ≤ 2*C ∧ |deriv f x| ≤ 2*C := by
  have h₁ : ContDiff ℝ 1 (deriv f) := h.smooth.deriv'
  rw [two_mul]
  exact ⟨point_trace (fun y => (h.smooth.differentiable (by norm_num) y).hasDerivAt) h.zero h.one x,
    point_trace (fun y => (h₁.differentiable (by norm_num) y).hasDerivAt) h.one h.two x⟩

theorem JetBounds.of_states (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : f =ᵐ[volume] density (base p)) (hq : g =ᵐ[volume] density (base q)) :
    JetBounds (f-g) (dist p q) := by
  obtain ⟨h₀,h₁,h₂⟩ := smooth_difference hf hg hp hq
  obtain ⟨a,b,c⟩ := jet_parts p q
  exact ⟨hf.sub hg,h₀.weaken (a.trans (jet_le _ _)),h₁.weaken (b.trans (jet_le _ _)),
    h₂.weaken (c.trans (jet_le _ _))⟩

theorem JetBounds.gap (h : JetBounds f C) (he : f =ᵐ[volume] deltaN p q) :
    dist (jet p) (jet q) ≤ 3*C := h.orders.jet_bound he

theorem Orders.scale (hf : Orders f C) (k : ℝ) : Orders (fun x => k*f x) (|k| * C) := by
  intro a ha j hj
  have he (i : ℕ) : diffN a i (fun x => k*f x) = fun x => k*diffN a i f x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [diffN_succ,diffN_succ,ih]
      ext
      simp only [inc,mul_sub]
  rw [he,mul_assoc]
  exact (hf a ha j hj).scale k

end Strong

end Attract

end PeriodicFronts
