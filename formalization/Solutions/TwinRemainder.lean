module
public import Solutions.TwinSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact decomposition after freezing the normalized density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

def Coupling.remTime (H : Coupling d) (l r x : ℝ) := ∫ t in Icc l r, H.remainder t x

namespace Coupling.Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem rem_cont (ht : H.regular t) (hx : x ∈ levels) :
    ContinuousAt (fun t => H.remainder t x) t := by
  have hp := (h₀.press_cont t (levels_open hx)).comp (x := t) (f := fun t => (t,x))
    (continuousAt_id.prodMk continuousAt_const)
  exact continuousAt_const.mul
    (((h₀.coef_time hx).continuousAt.neg.mul (continuousAt_const.mul
      (h₀.dr_cont.continuousAt.div_const _))).add
        (((h₀.lam_smooth ht).continuousAt.div_const _).mul hp))

theorem rem_int (ha : 0 < H.amp) (l r : ℝ) (hx : x ∈ levels) :
    IntegrableOn (fun t => H.remainder t x) (Icc l r) :=
  h₀.integrable _ _ (fun _ ht => h₀.rem_cont ht hx)
    fun _ _ => h₀.rem_bound ha _ (levels_open hx)

theorem decompose_time (ha : 0 < H.amp) (l r : ℝ) (hx : x ∈ levels) :
    H.integral l r x + 2*H.correction l r x =
      H.remTime l r x - 2*H.densityMode l x * H.squareTime l r x := by
  have h₁ := h₀.push_int ha l r hx
  have h₂ := h₀.rem_int ha l r hx
  have h₃ : IntegrableOn (fun t => H.coef t x) (Icc l r) :=
    (h₀.coef_time hx).continuousOn.integrableOn_compact isCompact_Icc
  have h₄ : IntegrableOn (fun t => H.drift l t x) (Icc l r) :=
    ((continuous_iff_continuousAt (f := fun t => H.drift l t x)).mpr fun t =>
      (h₀.drift_cont l t (levels_open hx)).comp (f := fun s => (s,x)) (x := t)
        (continuousAt_id.prodMk continuousAt_const)).continuousOn.integrableOn_compact isCompact_Icc
  unfold integral correction remTime squareTime
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ (h₄.const_mul 2),
    ← integral_sub h₂ (h₃.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [H.decompose]
  unfold drift densityMode
  ring

theorem exact_residual (hr : Law d F w v) (ha : 0 < H.amp) (l r : ℝ) (hx : x ∈ levels) :
    H.integral l r x + 2*H.correction l r x - F.travel w*linear F w (H.height l) x =
      H.remTime l r x - F.travel w*Reset.factor F w x*Reset.sample F w (H.height l) x -
        2*(H.densityMode l x * (H.squareTime l r x - F.travel w*F.second w x)) := by
  rw [h₀.decompose_time ha _ _ hx,hr.generator (h₀.green ha l).regular hx,h₀.dual ha l hx]
  unfold Reset.factor densityMode
  ring

end Coupling.Good

end Twin

end PeriodicFronts
