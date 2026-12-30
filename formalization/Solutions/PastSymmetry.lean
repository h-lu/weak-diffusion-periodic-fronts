module
public import Solutions.PastSkew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Every ancient physical variation is even in its primitive on the past half-line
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

variable {A : Vector}

theorem History.homogeneous (h : History ε η ν T s Φ n A)
    (hf : ∀ t, |F (electric Φ t)| ≤ M) : Homogeneous ε M (skew d A) := by
  intro t _ x
  let E := electric (translates Φ s)
  let m := Family.refN n s
  let p := A.rateG ε E m m t (d+x) - A.rateG ε E m m t (d-x)
  let g := fun y => A.h t (d+y)+A.h t (d-y)
  let q := A.k t (d+x)-A.k t (d-x)
  let B := F (E t)*(1-2*m t (d+x))
  have hv := h.linear.law t
  refine ⟨p,g,q,B,⟨(hv.mass _).fun_sub (hv.mass _),?_,?_⟩,?_,?_⟩
  · refine Eventually.of_forall fun y => ?_
    exact (((hv.first _).comp_const_add d y).fun_sub ((hv.first _).comp_const_sub d y)).congr_deriv
      (sub_neg_eq_add _ _)
  · exact (((hv.second _).comp_const_add d x).fun_add
      ((hv.second _).comp_const_sub d x)).congr_deriv (sub_eq_add_neg _ _).symm
  · have hn : 0 < m t (d+x) ∧ m t (d+x) < 1 := h.profile.interior _ _
    unfold B
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith only [hn.2],by linarith only [hn.1]⟩)).trans (hf _)
  have he : m t (d-x) = 1-m t (d+x) := h.profile.symm _ _
  unfold p q g B Vector.rateG
  rw [he]
  ring

theorem History.symmetry (h : History ε η ν T s Φ n A) (he : 0 < ε) (hc : RegularPeriodic ε η Φ)
    (hT : 0 < T) (ht : t ≤ 0) (x : ℝ) : A.G t (d+x) = A.G t (d-x) := by
  have hf : Continuous (fun p : X d => F (field (base p))) :=
    continuous_const.mul ((continuous_field d).comp (continuous_base d))
  obtain ⟨M,hm⟩ := hc.compact.exists_bound_of_continuousOn hf.continuousOn
  have hb (u : ℝ) : |F (electric Φ u)| ≤ M := by
    simpa only [Real.norm_eq_abs,electric] using hm _ (mem_range_self u)
  have hn := (abs_nonneg _).trans (hb 0)
  obtain ⟨C,hC,hg⟩ := h.skew_decay hT
  exact sub_eq_zero.mp ((h.homogeneous hb).vanish he hn h.skew_cont hC.le h.rate hg ht x)

end PastFlow

end Attract

end PeriodicFronts
