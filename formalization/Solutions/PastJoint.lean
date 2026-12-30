module
public import Solutions.PastRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The coupled finite-order regularity induction in space and time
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

theorem coeff_extend (hf : ContDiffOn ℝ (i:ℕ∞ω) f (Ioi 0)) :
    ContDiffOn ℝ (i:ℕ∞ω) (fun z => f z.1) forwardStrip :=
  hf.comp contDiffOn_fst (fun _ hz => hz.1)

theorem Vector.Linear.k_eq (h : A.Linear ε η f n) : A.k = spaceJet A.h 1 := by
  funext t x
  exact ((h.law t).second x).deriv.symm

theorem Vector.Linear.joint_order (h : A.Linear ε η f n)
    (hε : 0 < ε) (hf : ContDiff ℝ ∞ f) (hn : ContDiff ℝ ∞ (Function.uncurry n))
    (hr : Regular ε A.e A.h) (i : ℕ) :
    ContDiffOn ℝ (i:ℕ∞ω) A.e (Ioi 0) ∧
    ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry A.G) forwardStrip ∧
    ∀ j, ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry (spaceJet A.h j)) forwardStrip := by
  induction i with
  | zero => exact ⟨contDiffOn_zero.mpr h.charge.continuousOn,
      contDiffOn_zero.mpr h.mass.continuousOn,fun j => contDiffOn_zero.mpr (hr.strips j).cont⟩
  | succ i ih =>
    obtain ⟨he,hg,hh⟩ := ih
    have h₁ : ContDiffOn ℝ (i:ℕ∞ω) f (Ioi 0) := (hf.of_le (by simp)).contDiffOn
    have h₂ : ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry n) forwardStrip :=
      (hn.of_le (by simp)).contDiffOn
    refine ⟨?_,?_,hr.joint_succ hε he hh⟩
    · have hd : ContDiff ℝ (i:ℕ∞ω) (fun z => cubicSlope z z) := by
        unfold cubicSlope
        fun_prop
      have hz : ContDiffOn ℝ (i:ℕ∞ω) (fun t => A.G t 0) (Ioi 0) :=
        hg.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,mem_univ _⟩)
      exact contDiffOn_of_time_deriv (n := i) (g := A.rateE η f f) isOpen_Ioi
        (fun t _ => (h.law t).electric) (contDiffOn_const.mul
          (((hd.comp_contDiffOn h₁).mul he).sub hz))
    have hk : ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry A.k) forwardStrip := h.k_eq.symm ▸ hh 1
    have hd : ContDiffOn ℝ (i:ℕ∞ω) (Function.uncurry (A.rateG ε f n n)) forwardStrip :=
      ((contDiffOn_const.mul hk).add (((contDiffOn_const.mul (coeff_extend h₁)).mul
        ((contDiffOn_const.sub h₂).sub h₂)).mul (hh 0))).add
          ((contDiffOn_const.mul (coeff_extend he)).mul (h₂.mul (contDiffOn_const.sub h₂)))
    exact contDiffOn_of_partials (n := i) (v := A.rateG ε f n n) (w := A.h)
      (isOpen_Ioi.prod isOpen_univ) (fun z _ => (h.law z.1).mass z.2)
      (fun z _ => (h.law z.1).first z.2) hd (hh 0)

end PastFlow

end Attract

end PeriodicFronts
