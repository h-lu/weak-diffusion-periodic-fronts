module
public import Solutions.StrongDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz dependence of the reference orbit in the required weighted estimates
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

open SpaceJet

theorem phase_jet (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) :
    ∃ L ≥ (0:ℝ), ∀ s t, JetBounds (n s - n t) (L*|s-t|) := by
  obtain ⟨A,ha,h₀⟩ := phase_deriv c hν 0
  obtain ⟨B,hb,h₁⟩ := phase_deriv c hν 1
  obtain ⟨G,hg,h₂⟩ := phase_deriv c hν 2
  rw [dx_zero] at h₀
  simp only [dx_one] at h₁
  rw [show (2:ℕ) = 1+1 by rfl,dx_succ 1 n] at h₂
  simp only [dx_one] at h₂
  have hc := fun t => (c.rep.2.2.2.2 t (mem_univ _)).2.1
  have hd := fun t => (hc t).differentiable (by norm_num)
  have he (t : ℝ) : ContDiff ℝ 1 (deriv (n t)) := (hc t).deriv'
  have hf := fun t => (he t).differentiable (by norm_num)
  refine ⟨A+B+G,by positivity,fun s t => ?_⟩
  have hv : deriv (n s-n t) = deriv (n s)-deriv (n t) :=
    funext fun x => deriv_sub (hd s x) (hd t x)
  have hu : deriv (deriv (n s)-deriv (n t)) = deriv (deriv (n s))-deriv (deriv (n t)) :=
    funext fun x => deriv_sub (hf s x) (hf t x)
  refine ⟨(hc s).sub (hc t),(h₀ s t).weaken (mul_le_mul_of_nonneg_right (by linarith)
    (abs_nonneg _)),?_,?_⟩
  · rw [hv]
    exact (h₁ s t).weaken (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  rw [hv,hu]
  exact (h₂ s t).weaken (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

theorem phase_field (hc : RegularPeriodic ε η Φ) :
    ∃ L > (0:ℝ), ∀ s t, |electric Φ s - electric Φ t| ≤ L * |s-t| := by
  have hh : Continuous (fun p : X d => feedback (base p) / η) :=
    ((continuous_feedback d).comp (continuous_base d)).div_const _
  obtain ⟨A,hA⟩ := hc.compact.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 A,lt_max_of_lt_left one_pos,fun s t => ?_⟩
  apply slope_bound (fun u => hc.1.2.2.1 u (mem_univ _)) _ t s
  intro u
  simpa only [Real.norm_eq_abs] using (hA _ (mem_range_self u)).trans (le_max_right 1 A)

theorem phase_h (c : ProfileControl ε ν M K Φ n) (hc : RegularPeriodic ε η Φ) (hν : 0 < ν) :
    ∃ L > (0:ℝ), ∀ s t, hDist (Φ s) (Φ t) ≤ L*|s-t| := by
  obtain ⟨A,ha,hA⟩ := phase_jet c hν
  obtain ⟨B,hb,hB⟩ := phase_field hc
  have he := fun s => (c.rep.2.2.2.2 s (mem_univ _)).1
  refine ⟨3*A+B,by positivity,fun s t => ?_⟩
  rw [add_mul,mul_assoc]
  exact add_le_add ((hA s t).gap ((he s).sub (he t))) (hB s t)

theorem phase_cost (c : ProfileControl ε ν M K Φ n) (hc : RegularPeriodic ε η Φ)
    (hν : 0 < ν) :
    ∃ L, ∀ s t r, gapAt ν r (Φ s) (Φ t) ≤ exp (-r)*(L*|s-t|) := by
  obtain ⟨A,_,ha⟩ := phase_h c hc hν
  refine ⟨A + 2*K*(∫ x, shell d ν x),fun s t r => ?_⟩
  rw [add_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha s t) (exp_pos _).le) (c.bulk_time hν s t r)

end Strong

end Attract

end PeriodicFronts
