module
public import Solutions.PeriodicRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Forward limit sets in the strong topology
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η : ℝ} {U : Evolution d} {q : D d} {x : X d} {Φ : ℝ → X d}

theorem omega_iff_cluster : x ∈ Plan.omega U q ↔ MapClusterPt x atTop (U q) := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro hx s hs
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hs
    refine frequently_atTop.mpr fun a => ?_
    obtain ⟨y,⟨t,ht,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
      (hx (max 1 a) (lt_max_of_lt_left one_pos)) δ hδ
    exact ⟨t,(le_max_right _ _).trans ht,h (by rwa [Metric.mem_ball,dist_comm])⟩
  intro hf a _
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  obtain ⟨t,ht,h⟩ := frequently_atTop.mp (hf _ (Metric.ball_mem_nhds _ hδ)) a
  exact ⟨_,mem_image_of_mem _ (show t ∈ Ici a from ht),by rwa [dist_comm]⟩

theorem omega_sequence (hx : x ∈ Plan.omega U q) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun i => U q (t i)) atTop (𝓝 x) := by
  have he : ∀ i : ℕ, ∃ t : ℝ, (i : ℝ) ≤ t ∧ dist (U q t) x < 1 / ((i : ℝ)+1) := by
    intro i
    exact frequently_atTop.mp (mapClusterPt_iff_frequently.mp (omega_iff_cluster.mp hx)
      _ (Metric.ball_mem_nhds x (by positivity : 0 < 1 / ((i : ℝ)+1)))) _
  choose t ht hd using he
  exact ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (hd i).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem omega_singleton (hc : IsCompact (closure (U q '' Ici 1)))
    (hx : Plan.omega U q = {x}) : Tendsto (U q) atTop (𝓝 x) := by
  refine hc.tendsto_nhds_of_unique_mapClusterPt ?_ (fun y _ hy => ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact subset_closure (mem_image_of_mem _ ht)
  exact mem_singleton_iff.mp (hx ▸ (omega_iff_cluster.mpr hy) : y ∈ ({x} : Set (X d)))

theorem Plan.Flow.complete_image (h : Flow ε η U) (hΦ : RegularPeriodic ε η Φ)
    (a : ℝ) (ha : 0 ≤ a) : U (base (Φ 0)) '' Ici a = range Φ := by
  have he : EqOn (U (base (Φ 0))) Φ (Ici a) :=
    fun t ht => by simpa using h.2.2.2.2 Φ hΦ.1 0 t (ha.trans ht)
  rw [he.image_eq]
  obtain ⟨T,hT,hp⟩ := hΦ.2
  exact Subset.antisymm (image_subset_range _ _)
    (by rw [← hp.image_Icc hT a]; exact image_mono Icc_subset_Ici_self)

theorem Plan.Flow.omega_periodic (h : Flow ε η U) (hΦ : RegularPeriodic ε η Φ) :
    Plan.omega U (base (Φ 0)) = range Φ := by
  ext y
  constructor
  · intro hy
    have hi := hy 1 one_pos
    rwa [h.complete_image hΦ _ zero_le_one,hΦ.compact.isClosed.closure_eq] at hi
  intro hy a ha
  rw [h.complete_image hΦ _ ha.le,hΦ.compact.isClosed.closure_eq]
  exact hy

theorem omega_orbit_sequence (hi : (Plan.omega U q ∩ range Φ).Nonempty) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun i => distZero (U q (t i)) Φ) atTop (𝓝 0) := by
  obtain ⟨_,hx,θ,rfl⟩ := hi
  obtain ⟨t,ht,he⟩ := omega_sequence hx
  exact ⟨t,ht,squeeze_zero (fun _ => distZero_nonneg _ _) (fun _ => distZero_le _ _ θ)
    (tendsto_iff_dist_tendsto_zero.mp he)⟩

theorem omega_goal : Plan.OmegaGoal := by
  intro d ε η _ _ U h
  exact ⟨fun q _ hx => omega_singleton (h.2 q).1 hx,
    fun _ hΦ => h.1.omega_periodic hΦ, fun _ _ _ hi => omega_orbit_sequence hi⟩

end PeriodicFronts
