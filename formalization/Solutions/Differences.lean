module
public import Solutions.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial finite differences in L²

The increments make sense for arbitrary measurable representatives. We
record the first and second order product estimates needed at time zero.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open MeasureTheory Set Filter Real
open scoped Topology
set_option autoImplicit false
variable {f g k : ℝ → ℝ} {C D h : ℝ}

def inc (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+h)-f x

def diffN (h : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => inc h (diffN h n f)

theorem diffN_zero (h : ℝ) (f : ℝ → ℝ) : diffN h 0 f = f := rfl
theorem diffN_one (h : ℝ) (f : ℝ → ℝ) : diffN h 1 f = inc h f := rfl
theorem diffN_two (h : ℝ) (f : ℝ → ℝ) : diffN h 2 f = inc h (inc h f) := rfl
theorem diffN_succ (h : ℝ) (n : ℕ) (f : ℝ → ℝ) : diffN h (n+1) f = inc h (diffN h n f) := rfl

theorem inc_meas (hf : Measurable f) (h : ℝ) : Measurable (inc h f) :=
  (hf.comp (measurable_id.add measurable_const)).sub hf

theorem inc_congr (he : f =ᵐ[volume] g) (h : ℝ) : inc h f =ᵐ[volume] inc h g :=
  (he.comp_tendsto (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae).sub he

theorem diffN_meas (hf : Measurable f) (h : ℝ) (n : ℕ) : Measurable (diffN h n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact inc_meas ih h

theorem diffN_congr (he : f =ᵐ[volume] g) (h : ℝ) (n : ℕ) :
    diffN h n f =ᵐ[volume] diffN h n g := by
  induction n with
  | zero => exact he
  | succ n ih => exact inc_congr ih h

theorem diffN_add (h : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    diffN h n (fun x => f x + g x) = fun x => diffN h n f x + diffN h n g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diffN_succ,ih]; ext; simp only [diffN_succ,inc]; ring

theorem diffN_sub (h : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    diffN h n (fun x => f x - g x) = fun x => diffN h n f x - diffN h n g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diffN_succ,ih]; ext; simp only [diffN_succ,inc]; ring

theorem inc_bound (h : ℝ) (hb : ∀ᵐ x, |f x| ≤ C) : ∀ᵐ x, |inc h f x| ≤ C + C := by
  filter_upwards [hb, (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae.eventually hb]
    with x h₁ h₂
  exact (abs_sub _ _).trans (add_le_add h₂ h₁)

theorem diffN_bound (h : ℝ) (n : ℕ) (hb : ∀ᵐ x, |f x| ≤ C) :
    ∀ᵐ x, |diffN h n f x| ≤ 2^n*C := by
  induction n with
  | zero => simpa only [pow_zero,one_mul,diffN_zero] using hb
  | succ n ih =>
    rw [pow_succ,mul_right_comm,mul_two]
    exact inc_bound h ih

theorem Bound₂.inc (hf : Bound₂ f C) (h : ℝ) : Bound₂ (PeriodicFronts.inc h f) (C+C) :=
  (hf.translate h).sub hf

theorem Bound₂.diffN (hf : Bound₂ f C) (h : ℝ) (n : ℕ) :
    Bound₂ (PeriodicFronts.diffN h n f) (2^n*C) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul, diffN_zero] using hf
  | succ n ih =>
    rw [pow_succ,mul_right_comm,mul_two]
    exact ih.inc h

theorem inc_sweep (hk : Integrable k) (hm : Measurable f) (hb : ∀ᵐ x, |f x| ≤ C)
    (h : ℝ) : inc h (sweep k f) = sweep k (inc h f) := by
  have hi : ∀ x : ℝ, Integrable (fun z => k z * f (x-z)) := by
    intro x
    have hq := quasiMeasurePreserving_sub_left_of_right_invariant volume x
    exact hk.mul_bdd (c := C) (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      ((hq.tendsto_ae.eventually hb).mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
  funext x
  rw [inc, sweep_flip, sweep_flip, sweep_flip, ← integral_sub (hi _) (hi _)]
  simp only [inc, mul_sub, add_sub_right_comm x h]

theorem diffN_sweep (hk : Integrable k) (hm : Measurable f) (hb : ∀ᵐ x, |f x| ≤ C)
    (h : ℝ) (n : ℕ) : diffN h n (sweep k f) = sweep k (diffN h n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diffN_succ, ih, inc_sweep hk (diffN_meas hm _ _) (diffN_bound _ _ hb), diffN_succ]


theorem range_translate (hf : ∀ᵐ x, f x ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    ∀ᵐ x, f (x+h) ∈ Icc (0 : ℝ) 1 :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae.eventually hf

theorem inc_physical (hf : ∀ᵐ x, f x ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    ∀ᵐ x, |inc h f x| ≤ 1 := by
  filter_upwards [hf,range_translate hf h] with x hx hy
  rw [inc,abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem cube_difference (x y : ℝ) :
    |x^3-y^3| ≤ |x-y| * (2*(x^2 + y^2)) := by
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]

/-- Discrete integration by parts controls the quadratic first difference by
the second difference. No Sobolev embedding at the rough trace is used. -/
theorem inc_square_bound (hm : Measurable f) (hf : ∀ᵐ x, f x ∈ Icc (0 : ℝ) 1)
    (hi : MemLp (inc h f) 2 volume) :
    Bound₂ (fun x => (inc h f x)^2) (4 * size₂ (inc h (inc h f))) := by
  let z := inc h f
  let B := fun x => z x ^ 2
  let D := inc h z
  have hz : Measurable z := inc_meas hm h
  have hz' := inc_physical hf h
  have hb : MemLp B 2 volume := by
    refine hi.mono (hz.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hz'] with x hx
    change ‖(inc h f x)^2‖ ≤ ‖inc h f x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hd : MemLp D 2 volume := (Bound₂.inc ⟨hi,le_rfl⟩ h).1
  have h₃ : Integrable (fun x => z x ^ 3) := by
    refine (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi |>.mono'
      (hz.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hz'] with x hx
    change ‖z x ^ 3‖ ≤ z x ^ 2
    rw [Real.norm_eq_abs,abs_pow,pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  have hf₀ : ∀ᵐ x, ‖f x‖ ≤ 1 := hf.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have hf₁ : ∀ᵐ x, ‖f (x+h)‖ ≤ 1 :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae.eventually hf₀
  have H := h₃.bdd_mul hm.aestronglyMeasurable hf₀
  have G : Integrable (fun x => f (x+h) * z x ^ 3) := h₃.bdd_mul (hm.comp (measurable_id.add measurable_const)).aestronglyMeasurable hf₁
  have K := (measurePreserving_add_right volume h).integrable_comp_of_integrable H
  have he : size₂ B ^ 2 = ∫ x, f (x+h) * (z x ^ 3 - z (x+h) ^ 3) := by
    rw [size₂_sq hb]
    have h₀ : ∀ x, B x ^ 2 = f (x+h) * z x ^ 3 - f x * z x ^ 3 := by
      intro x
      unfold B z inc
      ring
    simp_rw [h₀, mul_sub]
    rw [integral_sub G H]
    have he' : Integrable (fun x => f (x+h) * z (x+h) ^ 3) := K
    rw [integral_sub G he',integral_add_right_eq_self (fun x => f x*z x^3)]
  let U := fun x => 2*(B x + B (x+h))
  have hu : Bound₂ U (4 * size₂ B) := by
    have H : Bound₂ B (size₂ B) := ⟨hb,le_rfl⟩
    exact ((H.add (H.translate h)).scale 2).weaken (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have hh : size₂ B ^ 2 ≤ size₂ D * (4 * size₂ B) := by
    rw [he]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (hd.integrable_mul hu.1).abs ?_).trans ((l2_pair_abs hd hu.1).trans
        (mul_le_mul_of_nonneg_left hu.2 (size₂_nn _)))
    filter_upwards [hf₁] with x hx
    rw [Real.norm_eq_abs] at hx
    change |f (x+h) * (z x ^ 3 - z (x+h) ^ 3)| ≤ |D x * U x|
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ U x by unfold U B; positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hx).trans ?_
    unfold D inc U B
    rw [abs_sub_comm (z (x+h))]
    exact cube_difference _ _
  refine ⟨hb, ?_⟩
  change size₂ B ≤ 4 * size₂ D
  nlinarith [size₂_nn B,size₂_nn D]

end PeriodicFronts
