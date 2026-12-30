module
public import Solutions.StripOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial jets after a waiting time independent of the solution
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

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


theorem interior (ha : 0 < a) (D₁ : ℕ → ℝ) (N : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧ Through N (values a D₁ V) := by
  induction N with
  | zero =>
    refine ⟨0,le_rfl,Through.start (fun i => i.slab.smooth _) (Growth.of_le one_pos ?_)⟩
    exact fun i => i.slab.amp i.t (i.strip le_rfl)
  | succ N ih =>
    obtain ⟨V,hV,h⟩ := ih
    obtain ⟨C,hC,hp⟩ := at_order ha hV h
    obtain ⟨T,L,hT,hL,hh⟩ := strip_estimate a C ha hC
    refine ⟨V+T,add_nonneg hV hT.le,(shorten h (le_add_of_nonneg_right hT.le)).succ ?_⟩
    rw [dx_succ]
    refine Growth.of_le hL ?_
    rintro ⟨p,t,ht⟩ x
    rw [dx_one]
    exact hh _ _ _ _ (hp p) t (by linarith only [ht.1]) ht.2 x

theorem estimates (ha : 0 < a) (D₁ : ℕ → ℝ) (N : ℕ) :
    ∃ V C : ℝ, 0 < V ∧ 0 < C ∧ ∀ p : Slab a D₁, ∀ t ∈ Icc (p.l+V) p.r,
      ∀ x, |iteratedDeriv N (p.u t) x| ≤ C := by
  obtain ⟨V,hV,h⟩ := interior ha D₁ N
  obtain ⟨C,hC,hb⟩ := h.bound _ le_rfl
  refine ⟨V+1,C,by positivity,hC,fun p t ht x => ?_⟩
  let i : Index a D₁ V := ⟨p,t,⟨by linarith only [ht.1],ht.2⟩⟩
  exact (hb i x).trans_eq (mul_one _)

theorem terminal (ha : 0 < a) (D₁ : ℕ → ℝ) (N : ℕ) :
    ∃ V C : ℝ, 0 < V ∧ 0 < C ∧ ∀ p : Slab a D₁,
      p.l + V ≤ p.r → ∀ x, |iteratedDeriv N (p.u p.r) x| ≤ C := by
  obtain ⟨V,C,hV,hC,he⟩ := estimates ha D₁ N
  exact ⟨V,C,hV,hC,fun p hp => he p _ (right_mem_Icc.mpr hp)⟩


end Interior

end PastFlow

end Attract

end PeriodicFronts
