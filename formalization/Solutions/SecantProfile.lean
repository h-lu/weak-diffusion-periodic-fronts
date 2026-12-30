module
public import Solutions.SecantLaw
public import ProofInterfaces.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Data on the periodic profile from the proved exponential tail estimates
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

variable {n m₀ : ST} {B₀ : ℕ → ℝ}

structure ProfileControl (ε ν M K : ℝ) (Φ : ℝ → X d) (n : ST) : Prop where
  cap : 0 < M
  tail : 0 < K
  field : ∀ t, |F (electric Φ t)| ≤ M
  rep : ClassicalDensity ε univ Φ n
  smooth : ContDiff ℝ ∞ (Function.uncurry n)
  edge : ∀ t x, 0 ≤ x → |1-n t (d+x)| ≤ K*exp (-2*ν*x) ∧ |n t (d-x)| ≤ K*exp (-2*ν*x)
  slope : ∀ t x, |spatialD n t x| ≤ K*farWeight d ν x
  time : ∀ t x, |deriv (fun u => n u x) t| ≤ K*farWeight d ν x
  higher : ∀ j : ℕ, ∃ C > (0:ℝ), ∀ t x, |iteratedDeriv (j+1) (n t) x| +
    |iteratedDeriv j (fun y => deriv (fun a => n a y) t) x| ≤ C*farWeight d ν x

theorem profile_control (hc : RegularPeriodic ε η Φ) (hk : 0 < K) (hb : ∀ j, 0 < B₀ j)
    (ht : TailProfile ε ν k K B₀ Φ) : ∃ M L n, ProfileControl ε ν M L Φ n := by
  obtain ⟨n,hn,hs,he⟩ := ht
  have hf : Continuous (fun p : X d => F (field (base p))) :=
    continuous_const.mul ((continuous_field d).comp (continuous_base d))
  obtain ⟨M,hm⟩ := hc.compact.exists_bound_of_continuousOn hf.continuousOn
  have hi (j : ℕ) (t x : ℝ) : |iteratedDeriv (j+1) (n t) x| +
      |iteratedDeriv j (fun y => deriv (fun a => n a y) t) x| ≤ B₀ j*farWeight d ν x := by
    obtain ⟨_,_,_,_,_,hj⟩ := he t
    exact hj j x
  have h₀ (t x : ℝ) : |spatialD n t x| + |deriv (fun u => n u x) t| ≤
      (K+B₀ 0)*farWeight d ν x := by
    have hh := (hi 0 t x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hk.le) (farWeight_pos _ _ _).le)
    simpa only [Nat.zero_add,iteratedDeriv_one,iteratedDeriv_zero,spatialD] using hh
  refine ⟨max 1 M,K+B₀ 0,n,lt_max_of_lt_left one_pos,add_pos hk (hb _),?_,hn,hs,?_,?_,?_,?_⟩
  · intro t
    simpa only [Real.norm_eq_abs,electric] using
      (hm (Φ t) (mem_range_self t)).trans (le_max_right 1 M)
  · intro t x hx
    obtain ⟨_,_,_,hl,_,_⟩ := he t
    have ht₀ := hn.2.2.2.2 t (mem_univ _)
    rw [abs_of_nonneg (sub_nonneg.mpr (ht₀.2.2.2.2 (d+x)).1.2),
      abs_of_nonneg (ht₀.2.2.2.2 (d-x)).1.1]
    have hh := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := K) (hb 0).le)
      (exp_pos (-2*ν*x)).le
    exact ⟨(hl x hx).1.2.trans hh,(hl x hx).2.2.trans hh⟩
  · exact fun t x => (le_add_of_nonneg_right (abs_nonneg _)).trans (h₀ t x)
  · exact fun t x => (le_add_of_nonneg_left (abs_nonneg _)).trans (h₀ t x)
  · exact fun j => ⟨B₀ j,hb j,hi j⟩

end Attract

end PeriodicFronts
