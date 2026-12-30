module
public import Solutions.StrongHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The drift contribution vanishes uniformly at short lag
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

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

variable {Q P : ℝ → Ambient}

theorem integrate_orders {W : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry n) (Ioo 0 t ×ˢ (univ : Set ℝ)))
    (hi : ∀ x, IntegrableOn (fun r => n r x) (Ioo 0 t))
    (hw : IntegrableOn W (Ioo 0 t)) (he : ∀ r ∈ Ioo 0 t, Orders (n r) (W r)) :
    Orders (fun x => ∫ r in Ioo 0 t, n r x) (∫ r in Ioo 0 t, W r) := by
  intro a ha j hj
  have hm : AEStronglyMeasurable (Function.uncurry fun r => diffN a j (n r))
      ((volume.restrict (Ioo 0 t)).prod volume) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      (diffN_cont a j hc).aestronglyMeasurable (μ := volume.prod volume)
        (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [(diffN_integral (v := n) a j hi).2,← integral_mul_const]
  apply bound₂_integral hm (hw.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact he r hr a ha j hj

theorem signal_cont_on (hε : 0 < ε) (hc : ContinuousOn Q (Icc 0 t)) :
    ContinuousOn (Function.uncurry (fun r => signal ε (t-r) (Q r)))
      (Ioo 0 t ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have h := hc.comp (continuous_fst.continuousOn (s := Ioo 0 t ×ˢ (univ : Set ℝ)))
    (fun _ h => Ioo_subset_Icc_self h.1)
  exact signal_tendsto hε (sub_pos.mpr hp.1.2) (continuous_fst.continuousWithinAt.tendsto.const_sub t)
    (h _ hp) continuous_snd.continuousWithinAt

def driftDiff (ε t : ℝ) (Q P : ℝ → Ambient) :=
  fun x => PeriodicFronts.drift ε Q t x - PeriodicFronts.drift ε P t x

def shortCost (ε t : ℝ) := heatCost ε * (2*√t)

theorem drift_orders (hε : 0 < ε) (ht : 0 < t)
    (hq : ContinuousOn Q (Icc 0 t)) (hp : ContinuousOn P (Icc 0 t))
    (h : ∀ r ∈ Ioo 0 t, Orders (fun x => signal ε (t-r) (Q r) x - signal ε (t-r) (P r) x)
      (heatCost ε / √(t-r) * C)) :
    Orders (driftDiff ε t Q P) (shortCost ε t*C) := by
  let V := fun r x => signal ε (t-r) (Q r) x - signal ε (t-r) (P r) x
  have hq' := signal_int hε ht.le hq
  have hp' := signal_int hε ht.le hp
  have he : driftDiff ε t Q P = fun x => ∫ r in Ioo 0 t, V r x :=
    funext fun x => (integral_sub (hq' x) (hp' x)).symm
  obtain ⟨hi,hc⟩ := singular_scaled ht.le (heatCost ε)
  rw [sub_zero] at hc
  have hm := integrate_orders (n := V)
    ((signal_cont_on hε hq).sub (signal_cont_on hε hp))
    (fun x => (hq' x).sub (hp' x)) (hi.mul_const C) h
  rw [integral_mul_const,hc] at hm
  rw [he]
  exact hm

end Strong

end Attract

end PeriodicFronts
