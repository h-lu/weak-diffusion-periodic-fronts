module
public import Solutions.PolynomialTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The envelope and the per-datum little-o estimate

The dominating function is the actual p-th moment of the perturbation.
No higher moment and no uniform integrability over the input ball are
needed for this pointwise-in-data limit.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology ENNReal
set_option autoImplicit false
variable {ν rate p C d : ℝ}

theorem tail_pointwise_limit (hr : 0 < rate) (p : ℝ) (x y : X d) (z : ℝ) :
    Tendsto (fun t => t^p * tail ν rate t x y z) atTop (𝓝 0) := by
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p rate hr).mul_const
    (exp (ν*|z-d|))).mul_const |deltaN x y z|
  rw [zero_mul,zero_mul] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (rpow_nonneg ht _) (tail_nonneg _ _ _ _ _ _)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [tail, ← mul_assoc, mul_assoc (t^p) (exp _) (exp _), ← exp_add,
    neg_mul,neg_add_eq_sub]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (rpow_nonneg ht _)) (abs_nonneg _)

theorem CapEstimate.tail_limit (he : CapEstimate ν rate p C) (hr : 0 < rate) (hp : 0 ≤ p)
    (x y : X d) (hw : weighted (moment d p) x y < ⊤) :
    Tendsto (fun t => t^p * ∫ z, tail ν rate t x y z) atTop (𝓝 0) := by
  simp_rw [← integral_const_mul]
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t z => t^p * tail ν rate t x y z)
    (fun z => C * (moment d p z * |deltaN x y z|)) ?_ ?_
    ((moment_int hw).const_mul C) (Eventually.of_forall fun z => tail_pointwise_limit hr p x y z)
  · exact Eventually.of_forall fun t =>
      ((tail_integrable ν rate t x y).const_mul (t^p)).aestronglyMeasurable
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg ht _) (tail_nonneg _ _ _ _ _ _))]
  exact he.tail_bound hp ht x y z

theorem CapEstimate.envelope_limit (he : CapEstimate ν rate p C) (hr : 0 < rate)
    (hp : 0 ≤ p) (x y : X d) (hw : weighted (moment d p) x y < ⊤) :
    Tendsto (fun t => t^p * envelope ν rate t x y) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p rate hr).mul_const
    (hDist x y)).add (he.tail_limit hr hp x y hw)
  simpa only [envelope,mul_add,mul_assoc,zero_mul,zero_add] using h

theorem moment_upper (hν : 0 < ν) (hr : 0 < rate) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Φ : ℝ → X d, MomentUpper Φ ν rate p C := by
  obtain ⟨C,hC,he⟩ := polynomial_cap hν hr hp
  exact ⟨C,hC,fun Φ θ x hw =>
    ⟨fun _ ht => he.envelope_bound hr x (Φ θ) hw ht,he.envelope_limit hr hp x _ hw⟩⟩

theorem envelope_tendsto (hν : 0 < ν) (hr : 0 < rate) (x y : X d) :
    Tendsto (fun t => envelope ν rate t x y) atTop (𝓝 0) := by
  obtain ⟨_,_,he⟩ := polynomial_cap hν hr (le_refl 0)
  have hw : weighted (moment d 0) x y < ⊤ := by rw [weight_zero]; exact ENNReal.ofReal_lt_top
  simpa using he.envelope_limit hr le_rfl x y hw

theorem envelope_goal : Plan.EnvelopeGoal := by
  intro d ν rate hν hr
  refine ⟨fun z => ?_,fun _ hL x y => envelope_summable hν hr hL x y,
    fun _ hp => moment_upper hν hr hp⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact (cap_integral (mul_nonneg hν.le (abs_nonneg _)) hr).2

end PeriodicFronts
