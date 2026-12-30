module
public import Solutions.PastDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passage to the limit at the integrable singularity of the heat derivative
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

variable {N J : ℕ → ST}

theorem Step.integral_limit (he : ∀ i, Step ε t (N i) (J i)) (hε : 0 < ε) (ht : 0 < t)
    (hb : ∀ i, UniformBound (J i) 0 t C)
    (hj : ∀ u x, Tendsto (fun i => J i u x) atTop (𝓝 (m₀ u x))) (x : ℝ) :
    Tendsto (fun i => ∫ r in Ioo 0 t, sweep (kernelX ε (t-r)) (J i r) x)
      atTop (𝓝 (∫ r in Ioo 0 t, sweep (kernelX ε (t-r)) (m₀ r) x)) := by
  refine tendsto_integral_of_dominated_convergence (fun r => heatCost ε / √(t-r)*C)
    (fun i => ((he i).int x).aestronglyMeasurable)
    ((singular_scaled ht.le (heatCost ε)).1.mul_const C) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact heatX_bdd hε (sub_pos.mpr hr.2)
      ((he i).nice _ (Ioo_subset_Icc_self hr)).2.1 (hb i r (Ioo_subset_Icc_self hr)) x
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact sweep_fixed_limit (F := fun i => J i r) (X := fun _ => x)
    (heatX_int hε (sub_pos.mpr hr.2)) (Eventually.of_forall fun i =>
      ⟨((he i).nice _ (Ioo_subset_Icc_self hr)).2.1,hb i _ (Ioo_subset_Icc_self hr)⟩)
    (fun z => hj r (x-z))

theorem Step.pass (hε : 0 < ε) (ht : 0 < t)
    (he : ∀ᶠ i in horizon, Step ε t (Family.refN (N i) s) (Family.refN (J i) s) ∧
      UniformBound (N i) s (s+t) C ∧ UniformBound (J i) s (s+t) D)
    (hn : Joint (fun i => Function.uncurry (N i)) (Function.uncurry n))
    (hj : Joint (fun i => Function.uncurry (J i)) (Function.uncurry m₀)) (x : ℝ) :
    n (s+t) x = sweep (kernel ε t) (n s) x + response ε m₀ s t x := by
  obtain ⟨σ,hσ,hu,hv⟩ := Joint.select_two hn hj he
  have hi (i : ℕ) := (hσ i).1
  have hl := Step.integral_limit (m₀ := Family.refN m₀ s) (C := D) hi hε ht
    (fun i r hr => (hσ i).2.2 _ ⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 _⟩)
    (fun r y => hv (s+r) y) x
  have hh : Tendsto (fun i => sweep (kernel ε t) (N (σ i) s) x) atTop
      (𝓝 (sweep (kernel ε t) (n s) x)) := by
    refine sweep_fixed_limit (C := C) (F := fun i => N (σ i) s) (X := fun _ => x)
      (heat_int hε ht) (Eventually.of_forall fun i => ⟨?_,(hσ i).2.1 _
        (left_mem_Icc.mpr (le_add_of_nonneg_right ht.le))⟩) (fun z => hu s (x-z))
    simpa only [Family.refN,add_zero] using ((hi i).nice 0 (left_mem_Icc.mpr ht.le)).1.1
  refine tendsto_nhds_unique (hu (s+t) x) ((hh.add hl).congr fun i => ?_)
  simpa only [Family.refN,add_zero] using ((hi i).eqn x).symm

end PastFlow

end Attract

end PeriodicFronts
