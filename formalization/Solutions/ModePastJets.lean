module
public import Solutions.ModeEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common bounds on the first two spatial derivatives over past segments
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


theorem Reference.neutral_jets (h : Reference D₀ W k K ε η) :
    ∃ C > (0:ℝ), ∀ t, (neutral D₀ ε).Jets C t := by
  obtain ⟨L,M,_,hM,he⟩ := h.raw_jets
  obtain ⟨A,hA,ha⟩ := h.localized
  obtain ⟨m,B,hm,hb⟩ := h.speed
  have hB := hm.trans_le ((hb 0).1.trans (hb 0).2)
  refine ⟨(A+B)*M,by positivity,fun t =>
    he (h.law t) (by positivity) (fun u _ => ⟨?_,fun x hx => ?_⟩)⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hb u).2.trans (le_add_of_nonneg_left hA.le))
  exact (ha u x hx).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB.le) (sqrt_nonneg _))

theorem Problem.past_jets (h : Problem D₀ W k K ε η s P) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ t, t ≤ s → ∃ b : ℝ, ∀ u ∈ Icc (t-R) t,
      (P.change (neutral D₀ ε) (fun _ => b)).Jets C u := by
  obtain ⟨L,M,hL,hM,hh⟩ := h.raw_jets
  obtain ⟨A,hA,ha⟩ := h.windows (R+L) (by positivity)
  refine ⟨A*M,by positivity,fun t ht => ?_⟩
  obtain ⟨b,hb⟩ := ha t ht
  refine ⟨-b,fun u hu =>
    hh (h.raw.combine (h.law s) (-b)) hA (fun v hv => (hb _ ?_).bound_change)⟩
  exact ⟨by linarith only [hu.1,hv.1],hv.2.trans hu.2⟩

theorem Mode.Jets.mono (h : P.Jets C t) (hu : C ≤ M) : P.Jets M t :=
  ⟨h.toBound.mono hu,fun x hx => (h.first x hx).trans hu,fun x hx => (h.second x hx).trans hu⟩

theorem Mode.Jets.change (hp : P.Jets C t) (hj : J.Jets M t)
    (hr : P.Regular) (hs : J.Regular) (hf : |f t| ≤ L) (hL : 0 ≤ L) :
    (P.change J f).Jets (C+L*M) t := by
  have hu (x y : ℝ) (hx : |x| ≤ C) (hy : |y| ≤ M) : |x+f t*y| ≤ C+L*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hx (mul_le_mul hf hy (abs_nonneg _) hL)
  have hb : Mix.Smooth (fun x => f t * J.G t x) := contDiffOn_const.mul (hs.space t)
  refine ⟨⟨hu _ _ hp.field hj.field,fun x hx => ?_⟩,fun x hx => ?_,fun x hx => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,add_mul,mul_assoc L]
    exact add_le_add (hp.mass x hx) (mul_le_mul hf (hj.mass x hx) (abs_nonneg _) hL)
  · simp only [Mode.change,Mix.dx_add (hr.space t) hb hx,Mix.dx_scale (hs.space t) hx]
    exact hu _ _ (hp.first x hx) (hj.first x hx)
  · simp only [Mode.change,Mix.dxx_add (hr.space t) hb hx,Mix.dxx_scale (hs.space t) hx]
    exact hu _ _ (hp.second x hx) (hj.second x hx)

theorem Mode.rebase (P J : Mode) (b : ℝ) (f : ℝ → ℝ) :
    (P.change J (fun _ => b)).change J (fun t => f t-b) = P.change J f := by
  unfold change
  congr 1
  · ext
    ring
  ext
  ring


end PastFlow

end Attract

end PeriodicFronts
