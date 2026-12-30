module
public import Solutions.HeatClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Real analytic Gaussian families in L¹
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

namespace GaussianFamily
open scoped NNReal ENNReal
variable {a : ℝ} {m : ℝ → ℝ}

def weight (m : ℝ → ℝ) (a x : ℝ) := m x * exp (-a * x^2)

def coeff (m : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :=
  weight m a x * ((-(x^2))^n / (n.factorial : ℝ))

open scoped Classical in
def vector (m : ℝ → ℝ) (a : ℝ) : L1 :=
  if hi : Integrable (weight m a) then hi.toL1 _ else 0

theorem vector_ae (hi : Integrable (weight m a)) :
    (vector m a : ℝ → ℝ) =ᵐ[volume] weight m a := by
  rw [vector, dif_pos hi]
  exact hi.coeFn_toL1

private theorem series (y : ℝ) : HasSum (fun n : ℕ => y^n / (n.factorial : ℝ)) (exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

theorem evaluate (m : ℝ → ℝ) (a y x : ℝ) :
    HasSum (fun n => y^n * coeff m a n x) (weight m (a+y) x) := by
  have h := (series (y * (-(x^2)))).mul_left (weight m a x)
  rw [show weight m a x * exp (y * (-(x^2))) = weight m (a+y) x by
    unfold weight
    rw [mul_assoc, ← exp_add, show -a*x^2 + y * (-(x^2)) = -(a+y)*x^2 by ring]] at h
  convert h using 1
  funext n
  rw [coeff, mul_pow]
  ring

theorem envelope (ha : 0 < a) (m : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |coeff m a n x| * (a/2)^n ≤ |weight m (a/2) x| := by
  have he : ((a/2)*x^2)^n / (n.factorial : ℝ) ≤ exp ((a/2)*x^2) :=
    le_hasSum (series ((a/2)*x^2)) n (fun i _ => by positivity)
  calc
    _ = |weight m a x| * (((a/2)*x^2)^n / (n.factorial : ℝ)) := by
      rw [coeff, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial),mul_pow]
      ring
    _ ≤ |weight m a x| * exp ((a/2)*x^2) :=
      mul_le_mul_of_nonneg_left he (abs_nonneg _)
    _ = _ := by
      simp only [weight, abs_mul, abs_of_pos (exp_pos _)]
      rw [mul_assoc, ← exp_add, show -a*x^2 + a/2*x^2 = -(a/2)*x^2 by ring]

theorem integrable_coeff (hc : Continuous m) (ha : 0 < a)
    (hi : Integrable (weight m (a/2))) (n : ℕ) : Integrable (coeff m a n) := by
  have h : Continuous (coeff m a n) := by unfold coeff weight; fun_prop
  refine (hi.abs.div_const ((a/2)^n)).mono' h.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x =>
    (Real.norm_eq_abs _).trans_le ((le_div_iff₀ (by positivity)).mpr (envelope ha m n x))

/-- A power series in the Gaussian exponent with a quantitative half-radius.
Absolute convergence in L¹ is established before identification of the sum. -/
theorem analytic (hc : Continuous m) (hi : ∀ b, 0 < b → Integrable (weight m b))
    (ha : 0 < a) : AnalyticAt ℝ (vector m) a := by
  let r : ℝ≥0 := ⟨a/2,(half_pos ha).le⟩
  have hr : 0 < r := show (0:ℝ) < a/2 from half_pos ha
  have hb := hi (a/2) (half_pos ha)
  have hn := integrable_coeff hc ha hb
  let c := fun n => (hn n).toL1 _
  have hcoe : ∀ n, (c n : ℝ → ℝ) =ᵐ[volume] coeff m a n := fun n => (hn n).coeFn_toL1
  let P : FormalMultilinearSeries ℝ ℝ L1 :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hrad : (r : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound (∫ x, |weight m (a/2) x|) fun n => ?_
    dsimp only [P]
    rw [ContinuousMultilinearMap.norm_mkPiRing, l1_norm_congr (hcoe n), ← integral_mul_const]
    exact integral_mono ((hn n).abs.mul_const _) hb.abs (envelope ha m n)
  refine ⟨P, r, hrad, by positivity, ?_⟩
  intro y hy
  have hym : y ∈ Metric.eball (0:ℝ) P.radius := Metric.eball_subset_eball hrad hy
  have hy' : |y| < a/2 := by
    rw [Metric.eball_coe, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact hy
  have hay : 0 < a+y := by linarith [(abs_lt.mp hy').1]
  let f := fun n => P n fun _ => y
  have hm : Summable fun n => ‖f n‖ := P.summable_norm_apply hym
  have hs := Lp.hasSum_coeFn_tsum (f := f) (tsum_eNorm_ne_top_iff_summable_norm.mpr hm)
  have he : ∀ᵐ x : ℝ, ∀ n, f n x = y^n * coeff m a n x := by
    refine ae_all_iff.mpr fun n => ?_
    have heq : f n = y^n • c n := by simp [f,P,ContinuousMultilinearMap.mkPiRing_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_smul (y^n) (c n), hcoe n] with x hx hx'
    simp only [hx,Pi.smul_apply,smul_eq_mul,hx']
  have hv : (∑' n, f n) = vector m (a+y) := by
    apply Lp.ext
    filter_upwards [hs,he,vector_ae (hi _ hay)] with x hx hx' hx''
    rw [hx'']
    apply HasSum.unique hx
    simp_rw [hx']
    exact evaluate m a y x
  rw [← hv]
  exact hm.of_norm.hasSum

end GaussianFamily

end FieldCone
end PeriodicFronts
