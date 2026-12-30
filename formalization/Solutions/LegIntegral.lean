module
public import Solutions.BranchWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Change of variables by an observation with possible reversals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {W : Window} {C : ℝ}

def legTimeAt (a b x : ℝ) := a+(b-a)*x

theorem leg_interior {a b : ℝ} (hw : b-a ∈ Icc W.short W.long) (hx : x ∈ Ioo (0:ℝ) 1) :
    a+W.short*min x (1-x) ≤ legTimeAt a b x ∧ legTimeAt a b x+W.short*min x (1-x) ≤ b := by
  have hh := W.pos
  unfold legTimeAt
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left x (1-x)) hh.le,
      mul_le_mul_of_nonneg_right hw.1 hx.1.le]
  linarith only [mul_le_mul_of_nonneg_left (min_le_right x (1-x)) hh.le,
    mul_le_mul_of_nonneg_right hw.1 (sub_nonneg.mpr hx.2.le)]

theorem leg_integral (g : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, g t) = (b-a)*∫ x in Ioo (0:ℝ) 1, g (legTimeAt a b x) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  change _ = (b-a)*∫ x in (0:ℝ)..1, g (a+(b-a)*x)
  rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left (fun t => g (a+t)),
    mul_zero,mul_one,intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

theorem small_mul_bounded {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : ∀ᶠ i in atTop, |v i| ≤ C) : Tendsto (fun i => v i * u i) atTop (𝓝 0) := by
  have hh := hu.abs.const_mul C
  rw [abs_zero,mul_zero] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ hh)
  filter_upwards [hv] with i hi
  rw [Real.dist_eq,sub_zero,abs_mul]
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

theorem leg_vanish (hw : ∀ i, b i-a i ∈ Icc W.short W.long) (hc : ∀ i, Continuous (f i))
    (hb : ∀ᶠ i in atTop, ∀ t, |f i t| ≤ C)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun i => f i (legTimeAt (a i) (b i) x)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in (a i)..(b i), f i t) atTop (𝓝 0) := by
  simp_rw [leg_integral]
  refine small_mul_bounded (C := W.long) ?_ (Eventually.of_forall fun i => ?_)
  · have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fun i x => f i (legTimeAt (a i) (b i) x))
      (f := fun _ => 0) (fun _ => C)
      (Eventually.of_forall fun i => ((hc i).comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (hb.mono fun _ hi => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hi _)
      (integrableOn_const (measure_Ioo_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioo).mono he)
    simpa only [integral_zero] using ht
  rw [abs_of_pos (W.pos.trans_le (hw i).1)]
  exact (hw i).2

def clampBand (g : ℝ → ℝ) := IccExtend band_order.le (band.domRestrict g)

theorem clampBand_eq (g : ℝ → ℝ) (hx : x ∈ band) : clampBand g x = g x :=
  IccExtend_of_mem band_order.le _ hx

theorem clampBand_cont (hg : ContinuousOn g band) : Continuous (clampBand g) :=
  continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hg)

theorem clampBand_bound (hg : ContinuousOn g band) : ∃ C : ℝ, ∀ x, |clampBand g x| ≤ C := by
  obtain ⟨y,hy,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨sLow,low_band⟩ hg.abs
  exact ⟨|g y|,fun x => hh (projIcc sLow sHigh band_order.le x).property⟩


variable {A : Sample d} {α β : ℝ}

theorem band_primitive (hg : ContinuousOn g band) :
    anchored (clampBand g) sHigh - anchored (clampBand g) sLow = ∫ s in band, g s := by
  have hc := clampBand_cont hg
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => anchored_deriv hc _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_of_le band_order.le,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ hx => clampBand_eq g hx

theorem Plan.Sample.Legal.observation_integral (h : A.Legal W) (hg : ContinuousOn g band)
    (ha : Tendsto (fun i => sensor (A.Y i) (a i)) atTop (𝓝 α))
    (hb : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 β)) :
    Tendsto (fun i => ∫ t in (a i)..(b i), clampBand g (sensor (A.Y i) t)*A.speed i t)
      atTop (𝓝 (anchored (clampBand g) β-anchored (clampBand g) α)) := by
  have hc := clampBand_cont hg
  refine (((anchored_deriv hc β).continuousAt.tendsto.comp hb).sub
    ((anchored_deriv hc α).continuousAt.tendsto.comp ha)).congr fun i => ?_
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := anchored (clampBand g) ∘ sensor (A.Y i))
    (fun t _ => (anchored_deriv hc _).comp t (h.obs_speed i _))
    (((hc.comp (h.2 i).1.2.1.1.sensor_cont).mul (h.speed_cont i)).intervalIntegrable _ _)

theorem Plan.Sample.Legal.leg_limit (h : A.Legal W) (hg : ContinuousOn g band)
    (ha : Tendsto (fun i => sensor (A.Y i) (a i)) atTop (𝓝 α))
    (hb : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 β))
    (hw : ∀ i, b i-a i ∈ Icc W.short W.long)
    (hc : ∀ i, Continuous (f i))
    (hf : ∀ᶠ i in atTop, ∀ t, |f i t| ≤ C)
    (hv : ∀ᶠ i in atTop, ∀ t, |A.speed i t| ≤ 15)
    (he : ∀ x ∈ Ioo (0:ℝ) 1,
      let u := fun i => legTimeAt (a i) (b i) x
      Tendsto (fun i => f i (u i)-clampBand g (sensor (A.Y i) (u i))*A.speed i (u i))
        atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in (a i)..(b i), f i t)
      atTop (𝓝 (anchored (clampBand g) β-anchored (clampBand g) α)) := by
  let j := fun i t => clampBand g (sensor (A.Y i) t)*A.speed i t
  have hj (i : ℕ) : Continuous (j i) :=
    ((clampBand_cont hg).comp (h.2 i).1.2.1.1.sensor_cont).mul (h.speed_cont i)
  obtain ⟨D,hd⟩ := clampBand_bound hg
  have hr : ∀ᶠ i in atTop, ∀ t, |f i t-j i t| ≤ C+D*15 := by
    filter_upwards [hf,hv] with i hi hi' t
    refine (abs_sub _ _).trans (add_le_add (hi t) ?_)
    unfold j
    rw [abs_mul]
    exact mul_le_mul (hd _) (hi' _) (abs_nonneg _) ((abs_nonneg _).trans (hd 0))
  have ht := (leg_vanish hw (fun i => (hc i).sub (hj i)) hr he).add
    (h.observation_integral hg ha hb)
  rw [zero_add] at ht
  refine ht.congr fun i => ?_
  exact (congrArg (· + ∫ t in (a i)..(b i), j i t)
    (intervalIntegral.integral_sub ((hc i).intervalIntegrable _ _)
      ((hj i).intervalIntegrable _ _))).trans (sub_add_cancel _ _)

end PeriodicFronts
