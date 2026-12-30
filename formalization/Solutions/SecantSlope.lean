module
public import Solutions.ProbeFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Classical spatial derivatives of a secant and of its drift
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

variable {n m₀ : ST} {E A : ℝ → ℝ}

theorem on_strips_congr (hn : OnStrips n) (he : ∀ t, 0 < t → m₀ t = n t) :
    OnStrips m₀ := by
  refine ⟨hn.cont.congr ?_,fun l r hl => ?_⟩
  · rintro ⟨t,x⟩ hx
    exact congrFun (he _ hx.1) x
  obtain ⟨C,hc,h⟩ := hn.bounded l r hl
  exact ⟨C,hc,fun t ht x => by rw [he _ (hl.trans_le ht.1)]; exact h _ ht _⟩

theorem diff_one (hn : SpatialRegular n) (hm : SpatialRegular m₀) (ht : 0 < t) :
    spatialD (diff n m₀) t = diff (spatialD n) (spatialD m₀) t := by
  ext x
  exact ((hn.dx t ht x).sub (hm.dx t ht x)).deriv

theorem diff_two (hn : SpatialRegular n) (hm : SpatialRegular m₀) (ht : 0 < t) :
    spatialD (spatialD (diff n m₀)) t = diff (spatialD (spatialD n)) (spatialD (spatialD m₀)) t := by
  rw [spatialD,diff_one hn hm ht]
  ext x
  exact ((hn.dxx t ht x).sub (hm.dxx t ht x)).deriv

theorem diff_reg (hn : SpatialRegular n) (hm : SpatialRegular m₀) :
    SpatialRegular (diff n m₀) := by
  refine ⟨hn.zero.sub hm.zero,on_strips_congr (hn.one.sub hm.one) (fun _ => diff_one hn hm),
    on_strips_congr (hn.two.sub hm.two) (fun _ => diff_two hn hm),?_,?_⟩
  · intro t ht x
    rw [diff_one hn hm ht]
    exact (hn.dx t ht x).sub (hm.dx t ht x)
  · intro t ht x
    rw [diff_two hn hm ht,diff_one hn hm ht]
    exact (hn.dxx t ht x).sub (hm.dxx t ht x)

theorem drift_dx (hn : SpatialRegular n) (hm : SpatialRegular m₀) (E : ℝ → ℝ)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (drift E n m₀ t) (-F (E t)*(-spatialD n t x-spatialD m₀ t x)) x :=
  (((hn.dx t ht x).const_sub 1).sub (hm.dx t ht x)).const_mul _

theorem drift_one (hn : SpatialRegular n) (hm : SpatialRegular m₀) (E : ℝ → ℝ)
    (ht : 0 < t) :
    spatialD (drift E n m₀) t = fun x => -F (E t)*(-spatialD n t x-spatialD m₀ t x) :=
  funext fun x => (drift_dx hn hm E ht x).deriv

theorem drift_reg (hn : SpatialRegular n) (hm : SpatialRegular m₀)
    (he : ContinuousOn E (Ioi 0)) :
    OnStrips (drift E n m₀) ∧ OnStrips (spatialD (drift E n m₀)) ∧
      SpatialDeriv (drift E n m₀) (spatialD (drift E n m₀)) := by
  have hf : OnStrips (fun t _ => -F (E t)) := (OnStrips.coeff (continuousOn_const.mul he)).neg
  refine ⟨hf.mul (((OnStrips.const 1).sub hn.zero).sub hm.zero),
    on_strips_congr (hf.mul (hn.one.neg.sub hm.one)) (fun _ => drift_one hn hm E),?_⟩
  intro t ht x
  rw [drift_one hn hm E ht]
  exact drift_dx hn hm E ht x

theorem forcing_reg (hm : SpatialRegular m₀) (he : ContinuousOn E (Ioi 0))
    (ha : ContinuousOn A (Ioi 0)) : OnStrips (forcing E A m₀) :=
  ((OnStrips.coeff (continuousOn_const.mul (he.sub ha))).mul
    ((OnStrips.const 1).sub ((OnStrips.const 2).mul hm.zero))).mul hm.one

end Attract

end PeriodicFronts
