module
public import Solutions.GaugeRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ordinary derivatives on open passages and continuity through all cuts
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


theorem ordinary_of_left (hf : HasDerivWithinAt f v (Iic t) t)
    (hd : DifferentiableAt ℝ f t) : HasDerivAt f v t :=
  hd.hasDerivAt.congr_deriv ((uniqueDiffWithinAt_Iic t).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hf)

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem dx (ht : t ∈ Ioo (H₀.P.hit j) (H₀.a j)) (hs : t ≤ s) :
    HasDerivAt (Xv H₀ ε P f j)
      ((Zv H₀ ε P f j t - Passage.D ((H₀.left j).x t)*Xv H₀ ε P f j t +
        rate f t*(H₀.left j).h t)/(5*η)) t := by
  have hi : H₀.regular t :=
    ⟨j,⟨ht.1,ht.2.trans (time h.toReference j).2⟩,ht.2.ne⟩
  refine ordinary_of_left (h.horizontal_left j hs) ?_
  exact ((h.raw.field.differentiable (by simp) t).add
    (((h.smooth hi).differentiableAt (by simp)).mul
      ((h.law s).field.differentiable (by simp) t))).const_mul _

theorem dz (ht : t ∈ Ioo (H₀.a j) (H₀.P.hit (j+1))) (hs : t ≤ s) :
    HasDerivAt (Zv H₀ ε P f j)
      (Vv H₀ ε P f j t + (-Zv H₀ ε P f j t / (H₀.left j).h t)*(H₀.left j).v t) t := by
  have hi : H₀.regular t :=
    ⟨j,⟨(time h.toReference j).1.trans ht.1,ht.2⟩,ht.1.ne'⟩
  rw [← h.post_rate_eq (Ioo_subset_Ioc_self ht) hs]
  refine ordinary_of_left (h.height_left j t) ?_
  exact (((h.raw.read_smooth h.toReference).differentiable (by simp) t).add
    (((h.smooth hi).differentiableAt (by simp)).mul
      (((h.law s).read_smooth h.toReference).differentiable (by simp) t))).const_mul _

theorem cx (j : ℤ) : Continuous (Xv H₀ ε P f j) := continuous_const.mul h.field_cont
theorem cz (j : ℤ) : Continuous (Zv H₀ ε P f j) := continuous_const.mul h.read_cont

theorem zero_start (j : ℤ) : Xv H₀ ε P f j (H₀.P.hit j) = 0 := by
  rw [Xv,horizontal,h.entry_zero,mul_zero]

theorem zero_end (j : ℤ) : Xv H₀ ε P f j (H₀.a j) = 0 := by
  rw [Xv,horizontal,h.leave_zero,mul_zero]

theorem zero_post (ht : t ∈ post H₀ j) : Xv H₀ ε P f j t = 0 := by
  rw [Xv,horizontal,h.post_zero ht,mul_zero]

theorem abs_x (j : ℤ) (t : ℝ) : |Xv H₀ ε P f j t| = |(matched H₀ ε P f).e t| := by
  rw [Xv,horizontal,abs_mul,(h.orient j).neg_abs,one_mul]

theorem abs_z (j : ℤ) (t : ℝ) :
    |Zv H₀ ε P f j t| = |(matched H₀ ε P f).read H₀.P.z t| := by
  rw [Zv,height,abs_mul,(h.orient j).abs_eq,one_mul]

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts
