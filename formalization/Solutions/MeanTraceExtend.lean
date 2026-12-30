module
public import Solutions.GridReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Extension of the quadratic estimate at fixed total weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem norm_extend (hz : z ∈ levels) (hy : y ∈ levels) (h : z ≤ y)
    (a b m k x : ℝ) :
    normSq z (adjust z a b k) m x ≤ normSq y (adjust y a b k) m x := by
  let S := move (adjust y a b k) m x
  have he : normSq z (adjust z a b k) m x = gram z S S := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    intro t ht
    simp only [summand,S,move,mix,adjust,point,if_pos ht.2,if_pos (ht.2.trans h)]
  rw [he]
  refine intervalIntegral.integral_mono_interval (μ := volume) le_rfl hz.1 h ?_
    (gram_int S S le_rfl hy hy.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := shorter hy (Ioc_subset_Icc_self ht)
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _)
    (one_div_pos.mpr (B_pos (levels_open ht'))).le)

theorem Passed.below (hp : Passed y a b m C) (hy : y ∈ levels) (hz : z ∈ levels)
    (h : z ≤ y) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    Passed z a b m C := by
  intro x hx
  obtain ⟨l,r,k,hl,hr,hi,h₁,h₂⟩ := hp x ⟨hx.1,hx.2.trans h⟩
  have he := endpoints hy (ordered y a k hb hy) hm hl hr hi
  rw [price_eq hy ⟨hl,hi.1.trans (hi.2.trans hr)⟩,
    price_eq hy ⟨hx.1.trans hi.2,hr⟩] at he
  have hx' : price z a b m k x ≤ C^2 := by
    rw [← price_eq hz hx]
    exact (norm_extend hz hy h a b m k x).trans (he.trans (max_le h₁ h₂))
  exact ⟨x,x,k,hx.1,hx.2,⟨le_rfl,le_rfl⟩,hx',hx'⟩

end MeanTrace

end PeriodicFronts
