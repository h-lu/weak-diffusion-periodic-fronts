module
public import Solutions.ObservationCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure averages of the signed response over either orientation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
  (hp : Pair d f w H X) (hH : 0 ≤ H) (hX : 0 ≤ X)
  (hc : 0 ≤ C) (hg : |localGap w (TrialFlow.signal f w)| ≤ C*(TrialFlow.trial d f w).Ni)
include hf hw hp hH hX hc hg

theorem row (hy : y ∈ levels) (hl : 0 < p) (hr : 0 < q)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ p * (B y * reach f)) (hv' : v ≤ q * (B y * reach f))
    (ht : ShareBound.average u v ≤ x) (hs : Fits H X C x V) :
    (∫ t in p..q, (TrialFlow.trial d f w).response t y) ≤
      |q-p| * V * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,hn,h₁,h₂⟩ := hp
  have hi := Ni_nonneg d f w
  have h₀ := mul_nonneg hc hi
  have hj := oriented hf hw h₁ h₂ hH hX h₀ ((le_abs_self _).trans hg)
    h₀ ((neg_le_abs _).trans hg) hy hl hr hu hv hu' hv'
  have h₃ := (upper_mono a b _ _ _ ht).trans (fit_upper hs hi hn)
  have h₄ := (upper_mono b a _ _ _ ht).trans
    (fit_upper hs hi (show b^2+a^2 ≤ (TrialFlow.trial d f w).Ni^2 by rwa [add_comm]))
  refine hj.trans ((add_le_add (mul_le_mul_of_nonneg_left h₃ (le_max_right _ _))
    (mul_le_mul_of_nonneg_left h₄ (le_max_right _ _))).trans_eq ?_)
  rcases le_total p q with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem point (hy : y ∈ levels) (hl : 0 < p) (hu : 0 ≤ u) (hu' : u ≤ p * B y * reach f)
    (ht : ShareBound.average u u ≤ x) (hs : Fits H X C x V) :
    |(TrialFlow.trial d f w).response p y| ≤ V * (TrialFlow.trial d f w).Ni := by
  obtain ⟨a,b,hn,h₁,h₂⟩ := hp
  have hi := Ni_nonneg d f w
  have h₀ := mul_nonneg hc hi
  have hj := signed hf hw h₁ h₂ hH hX h₀ ((le_abs_self _).trans hg)
    h₀ ((neg_le_abs _).trans hg) hy hl
  have he := (ShareBound.mono hu hu hu' hu').trans ht
  exact abs_le'.mpr ⟨hj.1.trans ((upper_mono _ _ _ _ _ he).trans (fit_upper hs hi hn)),
    hj.2.trans ((upper_mono _ _ _ _ _ he).trans
      (fit_upper hs hi ((add_comm _ _).le.trans hn)))⟩

end ObservationRate

end PeriodicFronts
