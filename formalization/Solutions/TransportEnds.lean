module
public import Solutions.TransportAbsolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both endpoint integrals vanish on compact positive time strips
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

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

theorem Drift.edge_limit (d : Drift ε h β j) {l : Filter ℝ} [IsCountablyGenerated l]
    (hs : 0 < s) (ht : s ≤ t)
    (he : ∀ r, 0 < r → Tendsto (h r) l (𝓝 0) ∧ Tendsto (spatialD h r) l (𝓝 0)) :
    Tendsto (endIntegral s t h) l (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := d.edge_reg.bounded s t hs
  have hx (r : ℝ) (hr : 0 < r) : Tendsto (edge h r) l (𝓝 0) := by
    simpa only [abs_zero,add_zero] using!
      (he r hr).2.abs.add (he r hr).1.abs
  unfold endIntegral
  simp_rw [intervalIntegral.integral_of_le ht]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc s t))
      (F := fun x r => edge h r x) (f := fun _ => 0) (fun _ => C)
      (Eventually.of_forall fun x => ((d.edge_cont hs t x).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc) (Eventually.of_forall fun x => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]; exact hb r (Ioc_subset_Icc_self hr) x)
      (integrableOn_const measure_Ioc_lt_top.ne)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hx r (hs.trans hr.1)))

theorem Drift.end_sum (d : Drift ε h β j) (hs : 0 < s) (ht : s ≤ t) :
    Tendsto (fun R => endIntegral s t h R + endIntegral s t h (-R)) atTop (𝓝 0) := by
  have hr := d.edge_limit (l := atTop) hs ht
    (fun r h => ⟨(d.tails r h).1.2,(d.tails r h).2.2⟩)
  have hl := d.edge_limit (l := atBot) hs ht
    (fun r h => ⟨(d.tails r h).1.1,(d.tails r h).2.1⟩)
  simpa only [add_zero] using! hr.add (hl.comp tendsto_neg_atTop_atBot)

def amount (W h : ST) (t : ℝ) := ∫ x, W t x * |h t x|

theorem Drift.amount_int (d : Drift ε h β j) (w : Test W P) (ht : 0 < t) :
    Integrable (fun x => W t x * |h t x|) := by
  obtain ⟨C,_,he⟩ := w.smooth.zero.bounded t t ht
  exact (d.finite t ht).abs.bdd_mul (c := C) (w.smooth.zero.space ht).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact he t ⟨le_rfl,le_rfl⟩ x)

theorem Drift.amount_lim (d : Drift ε h β j) (w : Test W P) (ht : 0 < t) :
    Tendsto (fun R => ∫ x in Icc (-R) R, W t x * |h t x|) atTop (𝓝 (amount W h t)) :=
  (aecover_Icc tendsto_neg_atTop_atBot tendsto_id).integral_tendsto_of_countably_generated
    (d.amount_int w ht)

end Transport

end Attract

end PeriodicFronts
