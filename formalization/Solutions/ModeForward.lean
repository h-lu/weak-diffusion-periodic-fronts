module
public import Solutions.ModeDriven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness of a primitive mode forward to any finite terminal time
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


namespace Mode

theorem Equation.forward (hp : P.Equation ε η s E Q Z) (hb : P.Decay l r)
    (hε : 0 < ε) (hη : 0 < η) (hz : ∀ t, Z t ∈ openLevels) (hr : r ≤ s)
    (he : P.e l = 0) (hg : ∀ x ∈ openLevels, P.G l x = 0) :
    ∀ t ∈ Icc l r, P.e t = 0 ∧ ∀ x ∈ openLevels, P.G t x = 0 := by
  have hβ : 0 < beta/η := by unfold beta; positivity
  let L := 7+4*(beta/η)
  have hL : 7 ≤ L := le_add_of_nonneg_right (by positivity)
  have h₀ (a : ℝ) (ha : a ∈ Icc l r) : P.e a = 0 := by
    by_contra hn
    obtain ⟨t,ht,b,C,hh,hu,hp',hC,hv,hm,hw⟩ :=
      weight_peak (hp.field.differentiable (by simp)) he ha hn L
    have hi := hp.driven hb hε hL hC hg hm t (Ioc_subset_Icc_self ht) _ (hz t)
    rw [hv] at hi
    have hj : -(b*P.G t (Z t)) ≤ |P.e t| := by
      refine (neg_le_abs _).trans ?_
      rwa [abs_mul,hh,one_mul]
    have hd : deriv PeriodicFronts.R (E t) * (b*P.e t) ≤ 3*|P.e t| := by
      rw [hu,(R_deriv _).deriv]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hp'.le
    rw [(hp.voltage (ht.2.trans hr)).deriv] at hw
    have hk : deriv PeriodicFronts.R (E t)*(b*P.e t) - b*P.G t (Z t) ≤ 4*|P.e t| :=
      by linarith only [hj,hd]
    unfold L at hw
    linarith only [hp',hw,mul_le_mul_of_nonneg_left hk hβ.le]
  intro t ht
  refine ⟨h₀ t ht,fun x hx => abs_nonpos_iff.mp ?_⟩
  have hh := hp.driven hb hε hL (le_refl (0:ℝ)) hg
    (fun u hu => by rw [h₀ u hu,abs_zero,mul_zero]) t ht x hx
  rwa [mul_zero] at hh

end Mode


end PastFlow

end Attract

end PeriodicFronts
