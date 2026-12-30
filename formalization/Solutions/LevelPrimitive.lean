module
public import Solutions.Unstretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the local limit across a moving interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {α : Type*} {l : Filter α} {g : ℝ → ℝ} {u : α → ℝ → ℝ}

theorem uniform_of_product_limit {s : Set ℝ} (hk : IsCompact s)
    (hc : ContinuousOn g s) (hu : ∀ y ∈ s, Tendsto (Function.uncurry u) (l ×ˢ 𝓝 y) (𝓝 (g y))) :
    TendstoUniformlyOn u g l s := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (hu x hx) (ε/2) (half_pos hε))
  have hh := Metric.tendsto_nhds.mp (hc x hx) (ε/2) (half_pos hε)
  refine ⟨_,hh.and (hb.filter_mono nhdsWithin_le_nhds),?_⟩
  filter_upwards [ha] with i hi y hy
  have hm : dist (u i y) (g x) < ε/2 := hab hi hy.2
  rw [dist_comm] at hm
  exact (dist_triangle _ (g x) _).trans_lt (by linarith only [hy.1,hm])

theorem level_segment (hy : y ∈ openLevels) : uIcc 0 y ⊆ openLevels := by
  intro x hx
  have he : (0:ℝ) ∈ openLevels := levels_open zero_level
  exact ⟨(lt_min he.1 hy.1).trans_le hx.1,hx.2.trans_lt (max_lt he.2 hy.2)⟩

theorem level_scale (hy : y ∈ openLevels) (hx : x ∈ uIcc (0:ℝ) 1) :
    y*x ∈ openLevels := by
  rw [uIcc_of_le zero_le_one] at hx
  rw [openLevels,mem_Ioo,← abs_lt,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans_lt (abs_lt.mpr hy)

theorem level_integral (hg : ContinuousOn g openLevels) (hy : y ∈ openLevels) :
    IntervalIntegrable g volume 0 y :=
  (hg.mono (level_segment hy)).intervalIntegrable

theorem level_primitive_deriv (hg : ContinuousOn g openLevels) (hy : y ∈ openLevels) :
    HasDerivAt (anchored g) (g y) y :=
  intervalIntegral.integral_hasDerivAt_right (level_integral hg hy)
    (hg.stronglyMeasurableAtFilter isOpen_Ioo _ hy) (hg.continuousAt (isOpen_Ioo.mem_nhds hy))

theorem level_primitive_smooth (hg : ContDiffOn ℝ ∞ g openLevels) :
    ContDiffOn ℝ ∞ (anchored g) openLevels := by
  apply contDiffOn_infty.mpr
  intro m
  exact (contDiffOn_of_time_deriv (n := m) isOpen_Ioo
    (fun _ hy => level_primitive_deriv hg.continuousOn hy)
    (hg.of_le (by simp))).of_le (by simp)

theorem anchored_scaled (g : ℝ → ℝ) (y : ℝ) :
    anchored g y = y * ∫ v in (0:ℝ)..1, g (y*v) := by
  simpa only [smul_eq_mul,mul_zero,mul_one,anchored] using
    (intervalIntegral.smul_integral_comp_mul_left g (a := 0) (b := 1) y).symm

theorem moving_primitive [l.IsCountablyGenerated] {f : α → ℝ}
    (hy : y ∈ openLevels) (hf : Tendsto f l (𝓝 y)) (hg : ContinuousOn g openLevels)
    (hc : ∀ᶠ i in l, ContinuousOn (u i) openLevels)
    (hu : ∀ x ∈ openLevels, Tendsto (Function.uncurry u) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun i => anchored (u i) (f i)) l (𝓝 (anchored g y)) := by
  simp_rw [anchored_scaled]
  apply hf.mul
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · filter_upwards [hc,hf.eventually (isOpen_Ioo.eventually_mem hy)] with i hi hi'
    exact hi.comp (continuous_const.mul continuous_id).continuousOn
      (fun _ hx => level_scale hi' hx)
  apply uniform_of_product_limit isCompact_uIcc (hg.comp
    (continuous_const.mul continuous_id).continuousOn (fun _ hx => level_scale hy hx))
  intro x hx
  exact (hu _ (level_scale hy hx)).comp
    (tendsto_fst.prodMk ((hf.comp tendsto_fst).mul tendsto_snd))

end PeriodicFronts
