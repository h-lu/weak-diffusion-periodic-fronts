module
public import Solutions.PastReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strict upper comparison on a closed space-time rectangle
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

variable {u₀ v₀ : ST}

theorem box_upper (hε : 0 < ε)
    (hc : Continuous (Function.uncurry u₀)) (ha : a ≤ b) (hR : 0 ≤ R)
    (h₀ : ∀ x ∈ Icc (-R) R, u₀ a x ≤ C)
    (h₁ : ∀ t ∈ Icc a b, ∀ x ∈ Icc (-R) R, R ≤ |x| → u₀ t x ≤ C)
    (hd : ∀ t ∈ Ioc a b, ∀ x ∈ Ioo (-R) R,
      ∃ (p : ℝ) (g : ℝ → ℝ) (q B : ℝ), ContactDerivatives u₀ t x p g q ∧
        p < ε*q + B*g x) (hx : |x| ≤ R) : u₀ b x ≤ C := by
  have hy : (b,x) ∈ Icc a b ×ˢ Icc (-R) R := ⟨right_mem_Icc.mpr ha,abs_le.mp hx⟩
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hy⟩ hc.continuousOn
  have hh : u₀ b x ≤ u₀ t z := hm hy
  refine hh.trans ?_
  by_contra! hp
  have ht' : a < t := ht.1.lt_of_ne (by rintro rfl; exact hp.not_ge (h₀ _ hz))
  have hz' : |z| < R := lt_of_not_ge fun he => hp.not_ge (h₁ _ ht _ hz he)
  have hz'' := abs_lt.mp hz'
  obtain ⟨p,g,q,B,he,hl⟩ := hd t ⟨ht',ht.2⟩ z hz''
  have hs : IsLocalMax (u₀ t) z := by
    filter_upwards [Icc_mem_nhds hz''.1 hz''.2] with y hy'
    exact hm (show (t,y) ∈ Icc a b ×ˢ Icc (-R) R from ⟨ht,hy'⟩)
  obtain ⟨h₁',h₂⟩ := spatial_max_sign hs he.space he.slope
  have hw := deriv_left_sign ht' he.time.hasDerivWithinAt (fun r hr =>
    hm (show (r,z) ∈ Icc a b ×ˢ Icc (-R) R from ⟨Icc_subset_Icc_right ht.2 hr,hz⟩))
  rw [h₁',mul_zero,add_zero] at hl
  exact hl.not_ge ((mul_nonpos_of_nonneg_of_nonpos hε.le h₂).trans hw)

def Homogeneous (ε M : ℝ) (u : ST) :=
  ∀ t : ℝ, t ≤ 0 → ∀ x : ℝ, ∃ (p : ℝ) (g : ℝ → ℝ) (q B : ℝ),
    ContactDerivatives u t x p g q ∧ |B| ≤ M ∧ p = ε*q + B*g x

theorem Homogeneous.neg (h : Homogeneous ε M u₀) :
    Homogeneous ε M (fun t x => -u₀ t x) := by
  intro t ht x
  obtain ⟨p,g,q,B,he,hb,hp⟩ := h t ht x
  exact ⟨_,_,_,B,he.neg,hb,by rw [hp]; ring⟩

end PastFlow

end Attract

end PeriodicFronts
