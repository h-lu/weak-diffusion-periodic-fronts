module
public import Solutions.TrialPathPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A fixed-width derivative formula for the observed contribution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def actualRate (f : Shape) (w : ℝ → ℝ) (l y : ℝ) :=
  if y = 1 then 0 else priorRate f w (max y (1-l)) - priorRate f w y +
    afterRate f w (max y (1-l)) / l

theorem actualPart_time (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
    (hL : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => actualPart (path G u) l y) (actualRate (path G t) w l y) t := by
  rcases hy.2.eq_or_lt with rfl|he
  · simpa [actualPart,actualRate] using hasDerivAt_const t (0:ℝ)
  have hy' : y ∈ levels := ⟨hy.1,he⟩
  have hm := split_mem hy' hL
  rw [actualRate,if_neg he.ne]
  exact (((prior_time h hl hw hm t).fun_sub (prior_time h hl hw hy' t)).fun_add
    ((after_time h hl hw hm t).div_const l)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => actualPart_eq (h.valid (rescaled u)) hy' hL)

variable {E : Type} [TopologicalSpace E] {S : Set E}
  {P Y L R : E → ℝ}
variable (h : SampleLimit A W k M G) (hw : Speed w) (hR : ContinuousOn R S)
include h hw hR

theorem path_priorRate (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => priorRate (path G (R e)) w (Y e)) S :=
  (hY.mul (path_dev h hw hR hY hy)).sub
    (((B_cont.comp_continuousOn hY).mul (path_grad h hw hR hY hy)).div_const _)

theorem path_afterRate (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => afterRate (path G (R e)) w (Y e)) S :=
  (((B_cont.comp_continuousOn hY).mul (path_dev h hw hR hY hy)).div_const _).sub
    ((continuousOn_const.sub hY).mul (path_priorRate h hw hR hY hy))

theorem path_actualRate (hL : ContinuousOn L S) (hl : ∀ e ∈ S, 0 < L e)
    (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => actualRate (path G (R e)) w (L e) (Y e)) S := by
  have hm : ContinuousOn (fun e => max (Y e) (1-L e)) S := hY.sup (continuousOn_const.sub hL)
  have he (e : E) (h₁ : e ∈ S) := split_mem (hy e h₁) (hl e h₁)
  refine (((path_priorRate h hw hR hm he).sub (path_priorRate h hw hR hY hy)).add
    ((path_afterRate h hw hR hm he).div hL fun _ hu => (hl _ hu).ne')).congr ?_
  exact fun _ hu => if_neg (hy _ hu).2.ne

end TrialFlow

end PeriodicFronts
