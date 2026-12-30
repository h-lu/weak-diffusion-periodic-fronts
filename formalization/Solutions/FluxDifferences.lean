module
public import Solutions.Differences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The quadratic flux and the two increment bounds

The factor 13 is independent of the data, the translation length and both
small parameters. The estimate applies even at the initial time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false
variable {d h C : ℝ} {n : ℕ} {f g : ℝ → ℝ}

theorem inc_of_deriv (hh : 0 < h) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hb : Bound₂ g C) : Bound₂ (inc h f) (C*h) := by
  have he : inc h f = fun x => ∫ z in Ioc 0 h, g (x+z) := by
    funext x
    rw [inc, ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_add_left,
      add_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
        (hg.intervalIntegrable _ _)]
  have ht : (∫ _ : ℝ in Ioc 0 h, C) = C*h := by
    rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hh.le, smul_eq_mul, mul_comm]
  rw [he, ← ht]
  exact bound₂_integral (F := fun z x => g (x+z))
    (hg.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
    (integrableOn_const measure_Ioc_lt_top.ne)
    (Eventually.of_forall fun z => hb.translate z)

theorem inc_density₂ (q : D d) (hh : 0 < h) : MemLp (inc h (density q)) 2 volume := by
  have hf := density_sub_ref_mem q
  have hg := (Bound₂.inc ⟨hf,le_rfl⟩ h).1
  have hr := (inc_of_deriv hh hasDeriv_ref refD_cont ⟨refD_mem,le_rfl⟩).1
  refine (hg.add hr).ae_eq (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,inc]
  ring

theorem diffN_density₂ (q : D d) (hh : 0 < h) (hn : 1 ≤ n) :
    MemLp (diffN h n (density q)) 2 volume := by
  induction n, hn using Nat.le_induction with
  | base => exact inc_density₂ q hh
  | succ n _ ih => exact (Bound₂.inc ⟨ih,le_rfl⟩ h).1

theorem mobility_inc₂ (hm : Measurable f) (hf : ∀ᵐ x, f x ∈ Icc (0 : ℝ) 1)
    (hi : MemLp (inc h f) 2 volume) :
    Bound₂ (inc h (fun x => f x * (1-f x))) (size₂ (inc h f)) := by
  refine Bound₂.mono ⟨hi,le_rfl⟩ (inc_meas (hm.mul (measurable_const.sub hm)) h).aestronglyMeasurable ?_
  filter_upwards [hf,range_translate hf h] with x hx hy
  simpa only [inc,mobility_eq hx,mobility_eq hy] using mobility_lip (f (x+h)) (f x)

theorem quadratic_second (x y z : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |(z*(1-z) - y*(1-y)) - (y*(1-y) - x*(1-x))| ≤
      |z-y-(y-x)| + ((z-y)^2 + 2*(y-x)^2) := by
  have hb : |1-y-z| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2,hz.2], by linarith [hy.1,hz.1]⟩
  have hc : |(z-y+(y-x))*(y-x)| ≤ (z-y)^2 + 2*(y-x)^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z-y+(y-x)),sq_nonneg (z-y-(y-x))]
  rw [show z*(1-z) - y*(1-y) - (y*(1-y) - x*(1-x)) =
    (1-y-z)*(z-y-(y-x)) - (z-y+(y-x))*(y-x) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ hc)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hb

theorem mobility_second₂ (hm : Measurable f) (hf : ∀ᵐ x, f x ∈ Icc (0 : ℝ) 1)
    (hi : MemLp (inc h f) 2 volume) :
    Bound₂ (diffN h 2 (fun x => f x * (1-f x))) (13 * size₂ (diffN h 2 f)) := by
  have hs := inc_square_bound hm hf hi
  have hd : Bound₂ (inc h (inc h f)) (size₂ (inc h (inc h f))) :=
    ⟨(Bound₂.inc ⟨hi,le_rfl⟩ h).1,le_rfl⟩
  have hb := hd.abs.add ((hs.translate h).add (hs.scale 2))
  refine Bound₂.mono (hb.weaken ?_) (diffN_meas (hm.mul (measurable_const.sub hm)) h 2).aestronglyMeasurable ?_
  · rw [diffN_two,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · filter_upwards [range_translate hf h,range_translate (range_translate hf h) h] with x hy hz
    exact (quadratic_second (f x) _ _ hy hz).trans (le_abs_self _)

theorem advective_diffN (q : D d) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (fun x => F (field q) * (density q x * (1-density q x))))
      (13 * |F (field q)| * size₂ (diffN h n (density q))) := by
  have he : ∀ k : ℕ, diffN h k (fun x => F (field q) * (density q x * (1-density q x))) =
      fun x => F (field q) * diffN h k (fun y => density q y * (1-density q y)) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [diffN_succ,ih]; ext; simp only [inc, diffN_succ, mul_sub]
  rw [he]
  have hi := inc_density₂ q hh
  rcases hn with rfl|rfl
  · refine ((mobility_inc₂ (density_measurable q) (data_range q) hi).scale _).weaken ?_
    rw [diffN_one]
    nlinarith [mul_nonneg (abs_nonneg (F (field q))) (size₂_nn (inc h (density q)))]
  · exact ((mobility_second₂ (density_measurable q) (data_range q) hi).scale _).weaken
      (le_of_eq (by ring))

end PeriodicFronts
