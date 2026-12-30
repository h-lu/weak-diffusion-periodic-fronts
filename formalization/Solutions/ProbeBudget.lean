module
public import Solutions.ProbeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strip budget in terms of the maximum physical distance on that strip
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

open Transport
variable {n m₀ : ST} {Z : ℝ → X d} {R : ℝ → ℝ}

def transportBound (d ν M K r H D : ℝ) :=
  exp (-r)*(exp H*totalCost d ν M K*D)

theorem transport_nonneg (hν : 0 < ν) (hm : 0 < M) (hk : 0 < K) (hd : 0 ≤ D)
    (d r H : ℝ) : 0 ≤ transportBound d ν M K r H D := by
  have hh := totalCost_pos hν hm hk d
  unfold transportBound
  positivity

theorem field_part (p q : X d) :
    |field (base p) - field (base q)| ≤ dist p q := by
  rw [dist_regular]
  exact (field_dist_le _ _).trans (le_add_of_nonneg_right dist_nonneg)

theorem mass_part {f : ℝ → ℝ} (hf : f =ᵐ[volume] deltaN p q) :
    (∫ x, |f x|) ≤ dist p q := by
  rw [dist_as_sum,integral_congr_ae (show (fun x => |f x|) =ᵐ[volume] (fun x => |deltaN p q x|)
    from hf.mono (fun _ h => congrArg _ h))]
  exact le_add_of_nonneg_left (hDist_nonneg _ _)

theorem probe_budget
    (hd : Drift ε (diff n m₀) (drift (electric Y) n m₀) (forcing (electric Y) (electric Z) m₀))
    (hw : Test (probe d ν R) (probeTime d ν R (speed ε ν (electric Z))))
    (hν : 0 < ν) (hm : 0 < M) (hk : 0 < K) (hD : 0 ≤ D)
    (ha : ∀ t ∈ Ioc (0:ℝ) T, Data d ε ν M K t (electric Y) (electric Z) n m₀)
    (he : ∀ t, 0 < t → diff n m₀ t =ᵐ[volume] deltaN (Y t) (Z t))
    (hh : ∀ t ∈ Icc (0:ℝ) T, dist (Y t) (Z t) ≤ D)
    (hr : ∀ t ∈ Icc (0:ℝ) T, r-H ≤ R t) :
    Budget ε T (transportBound d ν M K r H D) (diff n m₀) (drift (electric Y) n m₀)
      (forcing (electric Y) (electric Z) m₀) (probe d ν R) (probeTime d ν R (speed ε ν (electric Z))) := by
  intro t ht l b _
  have h₀ := Ioc_subset_Icc_self ht
  have hi := hh t h₀
  refine ((ha t ht).integral hd.pos hν hm hk R l b (hd.finite t ht.1)
    ((hd.price_reg hw).space ht.1) ((mass_part (he t ht.1)).trans hi)
    ((field_part (Y t) (Z t)).trans hi)).trans ?_
  have h₁ : exp (-(R t)) ≤ exp (-r)*exp H := by
    rw [← exp_add,exp_le_exp]
    linarith only [hr t h₀]
  unfold transportBound
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (totalCost_pos hν hm hk d).le) hD

end Attract

end PeriodicFronts
