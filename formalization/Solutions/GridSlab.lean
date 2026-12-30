module
public import Solutions.GridThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise checks on a proposed distance slab
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}

/-- Endpoints, a dyadic log tangent and its pressure scale, two heights, the
response rates, radius and exterior bounds, mesh size and the two sums. -/
structure Slab where
  lo : ℕ
  hi : ℕ
  power : ℕ
  scale : ℕ
  height : ℕ
  diagonal : ℕ
  rate : ℕ
  cap : ℕ
  radius : ℕ
  tail : ℕ
  steps : ℕ
  basic : ℕ
  bill : ℕ

def Slab.ratesOK (S : Slab) : Bool := decide (
    0 < S.diagonal ∧
    5*S.hi+14*base ≤ 20*downMul S.height S.height ∧
    15*S.hi+base ≤ 60*downMul S.diagonal S.diagonal ∧
    14*S.diagonal ≤ 25*S.rate ∧ min (point 79800) S.rate ≤ S.cap)

theorem rates_ok {S : Slab} (hr : S.ratesOK = true) :
    0 < val S.diagonal ∧
    val S.hi/4+7/10 ≤ val S.height^2 ∧
    val S.hi/4+1/60 ≤ val S.diagonal^2 ∧
    14/25*val S.diagonal ≤ val S.rate ∧
    min (798/1000) (val S.rate) ≤ val S.cap := by
  unfold Slab.ratesOK at hr
  obtain ⟨hp,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hr
  refine ⟨pos hp,?_,?_,?_,?_⟩
  · have hh := mono h₁
    simp only [add,factor,one,Nat.cast_ofNat] at hh
    linarith only [hh,lo_mul S.height S.height]
  · have hh := mono h₂
    simp only [add,factor,one,Nat.cast_ofNat] at hh
    linarith only [hh,lo_mul S.diagonal S.diagonal]
  · have hh := mono h₃
    simp only [factor,Nat.cast_ofNat] at hh
    linarith only [hh]
  · have hh := mono h₄
    rw [min_eq,single] at hh
    norm_num at hh ⊢
    exact hh

theorem slab_limits {S : Slab} (h : Zone d f w)
    (hx : distance (f.z sLow) ∈ Icc (val S.lo) (val S.hi))
    (hp : pressureOK S.lo S.scale S.power = true) (hr : S.ratesOK = true) :
    Limits d f w (val S.hi) (val S.height) (val S.scale) (val S.cap) (val S.rate) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := rates_ok hr
  exact limits h hx.2 (nn _) h₁ (pressure_ok hp hx.1) h₀ h₂ h₃ h₄

end Grid

end PeriodicFronts
