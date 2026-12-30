module
public import Solutions.MixComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Specialization to the exact source term in the frozen reset estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {E : Type*} [TopologicalSpace E] {S : Set E} {V : ℝ → E → ℝ}

namespace Flow
variable (F : Flow α k K l r)

def J (t : ℝ) := levelSize α (F.j t)

def input (γ t : ℝ) := clock γ l t * F.J t

def budget (γ t : ℝ) := credit l (levelSize α (F.g l)) (F.input γ) t

theorem initial_nonneg : 0 ≤ levelSize α (F.g l) :=
  size_nonneg (F.slice (left_mem_Icc.mpr F.interval.le)).finite

theorem J_nonneg (ht : t ∈ Icc l r) : 0 ≤ F.J t := size_nonneg (F.source_finite ht)

theorem input_int (γ : ℝ) : IntegrableOn (F.input γ) (Icc l r) :=
  IntegrableOn.continuousOn_mul (clock_cont γ l).continuousOn F.integrable isCompact_Icc

theorem budget_nonneg (γ : ℝ) (ht : t ∈ Icc l r) : 0 ≤ F.budget γ t :=
  credit_nonneg F.initial_nonneg (fun _ hu => mul_nonneg (clock_pos γ _ _).le
    (F.J_nonneg hu)) ht

theorem credit_eq (C γ b t : ℝ) :
    credit l (C*levelSize α (F.g l)+b) (fun u => C*F.input γ u) t =
      C*F.budget γ t + b := by
  rw [budget,credit,credit,intervalIntegral.integral_const_mul]
  ring

theorem compare (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S)) (hu : Captured l r S V)
    (h₀ : ∀ x ∈ S, V l x ≤ C*levelSize α (F.g l)+b)
    (hd : ∀ t ∈ F.regular, ∀ x ∈ S, C*F.budget γ t+b < clock γ l t * V t x →
      (∀ z ∈ S, V t z ≤ V t x) → ∃ (v : ℝ) (h : ℝ → ℝ),
      HasDerivAt (fun u => V u x) v t ∧ ContinuousAt h t ∧
      (∀ u ∈ F.regular, h u ≤ C*F.J u) ∧ γ*V t x+v < h t) :
    ∀ t ∈ Icc l r, ∀ x ∈ S, clock γ l t*V t x ≤ C*F.budget γ t+b := by
  have hi : IntegrableOn (fun u => C*F.input γ u) (Icc l r) := (F.input_int γ).const_mul C
  have hj (u : ℝ) (hu : u ∈ Icc l r) : 0 ≤ C*F.input γ u :=
    mul_nonneg hC (mul_nonneg (clock_pos _ _ _).le (F.J_nonneg hu))
  have hh := compare_credit (cuts := F.cuts) F.interval.le hγ hi hj
    (add_nonneg (mul_nonneg hC F.initial_nonneg) hb) hc hu h₀
  simp_rw [F.credit_eq] at hh
  apply hh
  intro t ht x hx hp hm
  obtain ⟨v,h,hv,he,hh,hl⟩ := hd t ht x hx hp hm
  refine ⟨v,h,hv,he,?_,hl⟩
  filter_upwards [F.open_regular.mem_nhds ht] with u hu
  rw [input,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hh u hu) (clock_pos _ _ _).le

theorem compare_zero (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S)) (hu : Captured l r S V)
    (h₀ : ∀ x ∈ S, V l x ≤ C*levelSize α (F.g l))
    (hd : ∀ t ∈ F.regular, ∀ x ∈ S, C*F.budget γ t < clock γ l t * V t x →
      0 < V t x → (∀ z ∈ S, V t z ≤ V t x) → ∃ (v : ℝ) (h : ℝ → ℝ),
      HasDerivAt (fun u => V u x) v t ∧ ContinuousAt h t ∧
      (∀ u ∈ F.regular, h u ≤ C*F.J u) ∧ γ*V t x+v < h t) :
    ∀ t ∈ Icc l r, ∀ x ∈ S, clock γ l t*V t x ≤ C*F.budget γ t := by
  have hh := F.compare hγ hC (le_refl 0) hc hu
  simp only [add_zero] at hh
  apply hh h₀
  intro t ht x hx hp
  exact hd _ ht _ hx hp (pos_of_mul_pos_right
    ((mul_nonneg hC (F.budget_nonneg γ (F.incl ht))).trans_lt hp) (clock_pos _ _ _).le)

end Flow

end Mix

end PeriodicFronts
