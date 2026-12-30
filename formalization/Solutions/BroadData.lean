module
public import Solutions.SigmoidNorm
public import ProofInterfaces.Packets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The wide physical perturbations of Section 9.4

The reference and both mixture components have the prescribed signed
mass. The field is left fixed. The two limits use respectively the weak
Sobolev graph and the exact physical half-line observation.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d a L : ℝ}

def broaden (x : X d) (a L : ℝ) : X d := by
  classical
  exact if h : a/L ∈ Icc (0 : ℝ) 1 then (regular_mixture x (wide x L) h).choose else x

theorem broaden_spec (x : X d) (ha : 0 < a) (hL : a ≤ L) :
    Broad (broaden x a L) x a L ∧
    hDist (broaden x a L) x = a/L * dist (jet (wide x L)) (jet x) ∧
    observe (base (broaden x a L)) =
      (1-a/L)*observe (base x) + a/L * observe (base (wide x L)) := by
  have hp := ha.trans_le hL
  have h : a/L ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr hL⟩
  rw [broaden,dite_eq_left h]
  obtain ⟨he,hn,hj⟩ := (regular_mixture x (wide x L) h).choose_spec
  refine ⟨⟨he,hn.trans ?_⟩,mixture_hDist h.1 he hj,mixture_observation hn⟩
  filter_upwards [(wide_spec x hp).1] with z hz
  rw [hz,sigmoid,show 2/L/2*(z-d) = (z-d)/L by field_simp]

theorem broaden_hDist (x : X d) (ha : 0 < a) :
    Tendsto (fun L => hDist (broaden x a L) x) atTop (𝓝 0) := by
  let C := floorS d / 2 + d + ‖(base x).val.fst‖
  have h₀ : Tendsto (fun L : ℝ => a/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := ((((h₀.pow 2).mul_const C).add ((h₀.mul_const a).mul_const (log 2))).sqrt).add
    (h₀.mul_const (derivativeCap x))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,sqrt_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun _ => hDist_nonneg _ _) ?_ h₁
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (1 : ℝ)] with L hL h₁
  have hp := ha.trans_le hL
  have hj := sigmoid_jet_le x (wide_spec x hp).1 (by positivity)
    ((div_le_iff₀ hp).mpr (by linarith))
  rw [(broaden_spec x ha hL).2.1]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ a/L)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [← sqrt_sq (show 0 ≤ a/L by positivity), ← sqrt_mul (sq_nonneg _)]
  rw [sqrt_sq (show 0 ≤ a/L by positivity)]
  apply sqrt_le_sqrt
  have hb := mul_le_mul_of_nonneg_left (wide_dist x hp) (sq_nonneg (a/L))
  refine hb.trans (le_of_eq ?_)
  unfold C
  field_simp
  ring

theorem ref_half_mass : (∫ z in Iio (0 : ℝ), ref z) = log 2 / 2 := by
  have he : sigmoid 2 0 = ref := by funext z; simp [sigmoid]
  simpa [he,show (1:ℝ)+1 = 2 by norm_num] using
    sigmoid_halfline (show (0 : ℝ) < 2 by norm_num) 0

theorem broaden_observe (x : X d) (ha : 0 < a) :
    Tendsto (fun L => observe (base (broaden x a L))) atTop
      (𝓝 (observe (base x) + 4*a * ∫ z in Iio (0 : ℝ), ref z)) := by
  have h₀ : Tendsto (fun L : ℝ => a/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ : Tendsto (fun L : ℝ => 2/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₂ := (((continuous_exp.tendsto _).comp (h₁.neg.mul_const |d|)).const_add 1).log
    (by norm_num)
  have he := ((h₀.const_sub 1).mul_const (observe (base x))).add
    ((h₀.mul_const (floorS d)).add (h₂.const_mul (2*a)))
  simp only [neg_zero,zero_mul,exp_zero,show (1:ℝ)+1 = 2 by norm_num,
    sub_zero,one_mul,zero_add] at he
  rw [ref_half_mass,show 4*a*(log 2 / 2) = 2*a*log 2 by ring]
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop a] with L hL
  have hp := ha.trans_le hL
  rw [(broaden_spec x ha hL).2.2,wide_observe x hp]
  simp only [Function.comp_apply]
  field_simp

end PeriodicFronts
