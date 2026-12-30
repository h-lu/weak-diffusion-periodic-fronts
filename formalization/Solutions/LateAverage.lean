module
public import Solutions.LateAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic estimate after combining the top observation and the late variation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep Green Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

def growth : ℝ := 5/4*((45/100)/(387/1000))

theorem average_cost (hm : 525/1000 < m) (hT : 0 ≤ T) (hp : p^2 ≤ M)
    (he : q*(q-p)*m ≤ (M-2*q*p+q^2)*(239/1000)+growth*T*(23/1000)) :
    q^2 ≤ M + 16/125*T := by
  have hu : 0 ≤ M-2*q*p+q^2 := by linarith only [hp,sq_nonneg (q-p)]
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith only [hm])
  unfold growth at he
  linarith only [mul_le_mul_of_nonneg_right hm.le hu,he,hu,
    mul_le_mul_of_nonneg_right hm.le hT,hT]

theorem average (hc : Cut w c) (hF : ContinuousOn F band)
    (hT : 0 ≤ T) (hp : (a*F sHigh-x)^2 ≤ M)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 387/1000 ≤ t →
      (a*F sHigh-x+a/2*(F sHigh-F (level t)))^2 ≤ M+growth*T*(1-t)) :
    (a*supplement w F c-x)^2 ≤ M + 16/125*T := by
  let q := a*supplement w F c-x
  let p := a*F sHigh-x
  have hu : 0 ≤ M-2*q*p+q^2 := by
    have hv : p^2 ≤ M := hp
    linarith only [hv,sq_nonneg (q-p)]
  have hb : 0 ≤ growth*T := mul_nonneg (by unfold growth; norm_num) hT
  apply average_cost hc.positive hT hp
  have ht := edge_linear (x := q*a) hc.speed hc hF hu hb
  have hv : q*(q-p) = q*a*(supplement w F c - F sHigh) := by
    unfold p q
    ring
  change q*(q-p)*Cubic.W w c ≤ _
  rw [hv]
  apply ht
  intro t hti he
  have hh := h t hti he
  change (p+a/2*(F sHigh-F (level t)))^2 ≤ _ at hh
  linarith only [hh,sq_nonneg (q-(p+a/2*(F sHigh-F (level t))))]

end LateTrace

end PeriodicFronts
