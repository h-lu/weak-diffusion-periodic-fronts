module
public import Solutions.JetEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the linear heat term in the given Sobolev metric

A single modulus, independent of the difference spacing, controls the
error for data in X. It is the Gaussian average of an L² translation gap.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t h C M : ℝ} {n : ℕ} {g : ℝ → ℝ}

def freeGap (ε t : ℝ) (g : ℝ → ℝ) :=
  average ε (fun z => translationGap g (-z)) (√t) 0

theorem freeGap_cont (hε : 0 < ε) (hg : MemLp g 2 volume) :
    Continuous (fun t => freeGap ε t g) :=
  (continuous_average hε ((continuous_translationGap hg).comp continuous_neg)
    (fun z => (abs_of_nonneg (size₂_nn _)).le.trans (translationGap_le hg (-z))) 0).comp
    continuous_sqrt

@[simp] theorem freeGap_zero (hε : 0 < ε) (g : ℝ → ℝ) : freeGap ε 0 g = 0 := by
  simp [freeGap,average_zero hε]

theorem freeGap_eq (hε : 0 < ε) (ht : 0 < t) (g : ℝ → ℝ) :
    freeGap ε t g = ∫ z, kernel ε t z * translationGap g z := by
  simp only [freeGap,average_eq hε ht,sweep_flip,zero_sub,neg_neg]

theorem freeGap_nonneg (hε : 0 < ε) (ht : 0 < t) (g : ℝ → ℝ) :
    0 ≤ freeGap ε t g := by
  rw [freeGap_eq hε ht]
  exact integral_nonneg fun z => mul_nonneg (heat_pos hε ht z).le (size₂_nn _)

theorem heat_translation_gap_int (hε : 0 < ε) (ht : 0 < t) (hg : MemLp g 2 volume) :
    Integrable (fun z => kernel ε t z * translationGap g z) :=
  (heat_int hε ht).mul_bdd (c := size₂ g + size₂ g)
    (continuous_translationGap hg).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ translationGap g z from size₂_nn _)]
      exact translationGap_le hg z)

theorem data_abs (q : D d) : ∀ᵐ z, |density q z| ≤ 1 :=
  (data_range q).mono fun _ hz => (abs_of_nonneg hz.1).le.trans hz.2

theorem free_difference (hε : 0 < ε) (ht : 0 < t) (x : X d) (hh : 0 < h)
    (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (fun y => sweep (kernel ε t) (density (base x)) y - density (base x) y))
      (freeGap ε t (jetEntry x n) * h^n) := by
  let f := diffN h n (density (base x))
  have hm : Measurable f := diffN_meas (density_measurable _) _ _
  have hb := diffN_bound h n (data_abs (base x))
  have hi : ∀ y : ℝ, Integrable (fun z => kernel ε t z * f (y-z)) := by
    intro y
    have hq := quasiMeasurePreserving_sub_left_of_right_invariant volume y
    refine (heat_int hε ht).mul_bdd (c := 2^n * 1) (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    exact (hq.tendsto_ae.eventually hb).mono fun z hz => by rw [Real.norm_eq_abs]; exact hz
  have he := bound₂_integral
    (F := fun z y => kernel ε t z * (f (y-z) - f y))
    (((heat_cont ε t).measurable.comp measurable_fst).mul
      ((hm.comp (measurable_snd.sub measurable_fst)).sub (hm.comp measurable_snd))).aestronglyMeasurable
    ((heat_translation_gap_int hε ht (jetEntry_mem x n)).mul_const (h^n))
    (Eventually.of_forall fun z => by
      have hz := (diffN_translation x hh hn z).scale (kernel ε t z)
      rw [abs_of_pos (heat_pos hε ht z),← mul_assoc] at hz
      exact hz)
  rw [integral_mul_const, ← freeGap_eq hε ht] at he
  rw [diffN_sub, diffN_sweep (heat_int hε ht) (density_measurable _) (data_abs _)]
  refine he.congr (Eventually.of_forall fun y => ?_)
  change (∫ z, kernel ε t z * (f (y-z) - f y)) = sweep (kernel ε t) f y - f y
  simp only [mul_sub,integral_sub (hi y) ((heat_int hε ht).mul_const (f y)),
    integral_mul_const,heat_mass hε ht,one_mul,sweep_flip]

def traceError (ε M t : ℝ) (x : X d) (n : ℕ) :=
  freeGap ε t (jetEntry x n) + nonlinearCost ε M t * (2 * size₂ (jetEntry x n))

theorem traceError_cont (hε : 0 < ε) (M : ℝ) (x : X d) (n : ℕ) :
    Continuous (fun t => traceError ε M t x n) := by
  refine (freeGap_cont hε (jetEntry_mem x n)).add ?_
  unfold nonlinearCost
  fun_prop

@[simp] theorem traceError_zero (hε : 0 < ε) (M : ℝ) (x : X d) (n : ℕ) :
    traceError ε M 0 x n = 0 := by
  simp [traceError,freeGap_zero hε,nonlinearCost]

theorem trace_difference (hε : 0 < ε) (hη : 0 < η) (x : X d) (ht : 0 < t)
    (hM : 0 ≤ M) (hm : ∀ s ∈ Ioo 0 t, |amplitude hε hη (base x) s| ≤ M)
    (hc : nonlinearCost ε M t ≤ 1/2) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    Bound₂ (diffN h n (fun z => density (evolveD hε hη (base x) t) z - density (base x) z))
      (traceError ε M t x n * h^n) := by
  have he := diffSize_short hε hη (base x) ht hh hn hM hm hc
  have hd := diffN_update hε hη (base x) ht hh hn hm
    (fun s hs => (he s (Ioo_subset_Ioc_self hs)).trans
      (mul_le_mul_of_nonneg_left (diffSize_initial x hh hn) (by norm_num)))
  have hf := free_difference hε ht x hh hn
  rw [diffN_sub] at hd hf ⊢
  rw [traceError,add_mul,mul_assoc (nonlinearCost _ _ _),mul_assoc 2]
  exact (hf.add hd).congr (Eventually.of_forall fun _ => by dsimp only; ring)

end PeriodicFronts
