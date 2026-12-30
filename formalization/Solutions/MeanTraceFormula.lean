module
public import Solutions.MeanTraceGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar interval test for a weighted pressure difference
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
variable {U : ℝ → ℝ}

def price (z a b m k x : ℝ) :=
  a^2*z + 2*a*(k-m)*z + k^2*distance z +
    b^2*(z^3/3-z^5/5) + 2*b*(k-m)*z^3/3 + b*m*(z^2-x^2) +
    m^2*(distance x+2*tailLog z x) - 2*k*m*firstCol z x

def amount (z a b : ℝ) := (a-b)*z + b*z^3

theorem price_eq (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (a b m k : ℝ) :
    normSq z (adjust z a b k) m x = price z a b m k x := by
  have hj := right_mem_Icc.mpr hz.1
  rw [normSq,move,gram_square hz,adjust,gram_square hz,gram_mix hz,
    moment_norm hz,moment_pair hz hj,moment_pair hz hx,
    gram_comm z (point z) (point x),gram_last hz hx,gram_last hz hj,col_last,
    gram_point hz hx hx le_rfl]
  unfold firstCol price
  simp only [firstCol]
  ring

theorem amount_eq (hz : z ∈ levels) (a b : ℝ) :
    (∫ t in (0:ℝ)..z, density a b t) = amount z a b := by
  have hh (t : ℝ) : HasDerivAt (fun t => amount t a b) (density a b t) t := by
    refine (((hasDerivAt_id' t).const_mul (a-b)).add
      (((hasDerivAt_id' t).pow 3).const_mul b)).congr_deriv ?_
    norm_num [density]
    ring
  rw [integrate hz.1 ((density_cont a b).intervalIntegrable _ _)
    (fun t _ => (hh t).continuousAt) (fun t _ => hh t)]
  simp [amount]

def Passed (z a b m C : ℝ) :=
  ∀ x ∈ Icc 0 z, ∃ l r k, 0 ≤ l ∧ r ≤ z ∧ x ∈ Icc l r ∧
    price z a b m k l ≤ C^2 ∧ price z a b m k r ≤ C^2

theorem weighted (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hx : x ∈ Icc 0 z) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hs : cost U z ≤ T^2) (hp : Passed z a b m C) :
    |(∫ t in (0:ℝ)..z, density a b t * U t) - m*U x| ≤ C*T := by
  obtain ⟨l,r,k,hl,hr,hx',h₁,h₂⟩ := hp _ hx
  apply le_of_sq_le_sq _ (mul_nonneg hC hT)
  rw [sq_abs,mul_comm C,mul_pow,← adjust_integral hu hz he a b k]
  refine le_trans (read_bound hu hz he (ordered z a k hb hz) hm hl hr hx' ?_ ?_)
    (mul_le_mul_of_nonneg_right hs (sq_nonneg C))
  · rwa [price_eq hz ⟨hl,hx'.1.trans (hx'.2.trans hr)⟩]
  rwa [price_eq hz ⟨hx.1.trans hx'.2,hr⟩]

end MeanTrace

end PeriodicFronts
