module
public import Solutions.WidthBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sufficient data for the mass increments in both orders
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Radial Moving

structure Budget (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p m c a b s t : ℝ) : Prop where
  price : 0 < p
  density : 0 < m
  rate : 0 ≤ c
  large : 0 ≤ a
  small : 0 ≤ b
  negSlope : 0 ≤ s
  posSlope : 0 ≤ t
  cap : mass f w p (capLength d) ≤ gap d
  floor : Minorant f w p (capLength d) m c
  shrink : Shrink c s
  stretch : Stretch c t
  excess : ∀ y ∈ Ico (f.z sLow) 1, p * (actualMass f (1-y) - mass f w p (1-y)) ≤ m*a*(1-y)
  surplus : 1/2 ≤ m*b

theorem linear_excess (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : p*Ceiling.scaled d - 1 ≤ u)
    (hl : u ≤ 2*(1+(G t).z sLow)*(v+p*(Sweep.reach (G t)-JointMass.tariff (G t))))
    (ha : u+v*(1-(G t).z sLow) ≤ m*a) (hy : y ∈ Ico ((G t).z sLow) 1) :
    p * (actualMass (G t) (1-y) - mass (G t) w p (1-y)) ≤ m*a*(1-y) := by
  have hf := ho.1 t
  have hy' := outer_mem hf hy
  have hz := (hf.level low_band).1
  have hs := sub_nonneg.mpr hy.2.le
  have h₁ : 0 < 1+y := by linarith only [hy'.1]
  have h₂ : 0 ≤ volumeFactor y := by
    unfold volumeFactor
    exact mul_nonneg zero_le_two
      (sub_nonneg.mpr (log_le_log h₁ (by linarith only [hy.2])))
  have h₃ : u * (1 / (1+y)) ≤ 2*(v+p*(Sweep.reach (G t)-JointMass.tariff (G t))) := by
    have hm : 0 ≤ v+p*(Sweep.reach (G t)-JointMass.tariff (G t)) :=
      nonneg_of_mul_nonneg_right (hu.trans hl) (by linarith only [hz])
    rw [← mul_div_assoc,mul_one,div_le_iff₀ h₁]
    linarith only [hl,mul_le_mul_of_nonneg_right hy.1 hm]
  refine (excess_le hn hw ho t hy' hp).trans ?_
  have h₄ := (mul_le_mul_of_nonneg_right he h₂).trans
    (mul_le_mul_of_nonneg_left (volume_bound hy') hu)
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (1-y)),
    mul_le_mul_of_nonneg_right ha hs,mul_nonneg (mul_nonneg hv hs) (sub_nonneg.mpr hy.1)]

end WidthBound

end PeriodicFronts
