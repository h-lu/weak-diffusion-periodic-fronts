module
public import Solutions.RationalRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure majorant cut off at the global response bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def clip (a c k x : ℝ) := min a (c * factor (x*k) (x*k))

def budget (a c t : ℝ) := a*t + c*(40/11/blend t)

theorem clip_nonneg (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    0 ≤ clip a c k x :=
  le_min ha (mul_nonneg hc (factor_pos (mul_nonneg hx hk) (mul_nonneg hx hk)).le)

theorem clip_anti (a : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    AntitoneOn (clip a c k) (Ici 0) := by
  intro x hx y _ he
  have hu := mul_nonneg (mem_Ici.mp hx) hk
  have hv := mul_le_mul_of_nonneg_right he hk
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (mono hu hu hv hv) hc)

theorem clip_cont (a c : ℝ) (hk : 0 ≤ k) :
    ContinuousOn (clip a c k) (Ici 0) := by
  have hh : ∀ x ∈ Ici (0:ℝ), blend (x*k)*blend (x*k) ≠ 0 := by
    intro x hx
    exact mul_self_ne_zero.mpr (blend_pos (mul_nonneg (mem_Ici.mp hx) hk)).ne'
  have hd : ContinuousOn (fun x => blend (x*k)) (Ici 0) := by unfold blend; fun_prop
  exact continuousOn_const.inf (continuousOn_const.mul
    (ContinuousOn.div (f := fun x => 1+3/20*(x*k+x*k)) (by fun_prop) (hd.mul hd) hh))

theorem clip_interval (a c : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (he : p ≤ q) :
    IntervalIntegrable (clip a c k) volume p q :=
  ContinuousOn.intervalIntegrable_of_Icc he ((clip_cont a c hk).mono
    (fun _ hx => hp.trans hx.1))

theorem remainder (ht : 0 ≤ t) (hy : t ≤ y) :
    (y-t) * factor t y ≤ 40/11/blend t := by
  have hp := blend_pos ht
  have hq := blend_pos (ht.trans hy)
  unfold factor
  field_simp
  unfold blend
  nlinarith only [ht,sq_nonneg t]

end RationalResponse

end PeriodicFronts
