module
public import Solutions.UniformTails
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith

/-!
# Completeness of the physical data and a whole-line compactness criterion
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d : ℝ}

theorem completeD (d : ℝ) : CompleteSpace (D d) := by
  let s : Set Ambient := {q | (∀ᵐ x : ℝ, step x + q.fst x ∈ Icc (0:ℝ) 1) ∧ (∫ x, q.fst x) = -d}
  have : IsClosed s := by
    apply IsSeqClosed.isClosed
    intro u q hu h
    have hf : Tendsto (fun n => (u n).fst) atTop (𝓝 q.fst) :=
      ((WithLp.continuous_fst 1 L1 ℝ).tendsto _).comp h
    constructor
    · obtain ⟨φ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
      filter_upwards [he,ae_all_iff.mpr (fun n => (hu (φ n)).1)] with x hx h'
      exact isClosed_Icc.mem_of_tendsto (hx.const_add (step x)) (Eventually.of_forall h')
    · have he := ((partialMass univ).continuous.tendsto _).comp hf
      simp only [Function.comp_def,partialMass_apply,Measure.restrict_univ] at he
      exact tendsto_nhds_unique he (tendsto_const_nhds.congr (fun n => (hu n).2.symm))
  exact IsClosed.completeSpace_coe (s := s)

theorem density_subsequence {u : ℕ → D d} {q : D d} (h : Tendsto u atTop (𝓝 q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x, Tendsto (fun n => density (u (φ n)) x) atTop (𝓝 (density q x)) := by
  have hf : Tendsto (fun n => (u n).val.fst) atTop (𝓝 q.val.fst) :=
    ((WithLp.continuous_fst 1 L1 ℝ).tendsto _).comp ((continuous_subtype_val.tendsto _).comp h)
  obtain ⟨φ,hφ,he⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  exact ⟨φ,hφ,he.mono fun x hx => hx.const_add (step x)⟩

theorem compact_closure_of_cauchy {α : Type*} [MetricSpace α] [CompleteSpace α] {s : Set α}
    (h : ∀ u : ℕ → α, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    IsCompact (closure s) := by
  apply IsSeqCompact.isCompact
  intro x hx
  choose y hy hr using fun n => Metric.mem_closure_iff.mp (hx n)
    (1 / ((n:ℝ) + 1)) (by positivity)
  obtain ⟨φ,hφ,hc⟩ := h y hy
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a,mem_closure_iff_seq_limit.mpr ⟨_,fun n => hy (φ n),ha⟩,φ,hφ,
    tendsto_of_tendsto_of_dist ha ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact (dist_comm _ _).le.trans (hr (φ n)).le


variable {L M : ℝ} {f : ℕ → ℝ → ℝ} {u : ℕ → D d}

theorem compact_values (hu : ∀ n, |field (u n)| ≤ M) (hf : ∀ n x, f n x ∈ Icc (0:ℝ) 1)
    (hL : 0 ≤ L) (hl : ∀ n x y, |f n x - f n y| ≤ L * |x-y|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => field (u (φ n))) ∧
      ∀ x, CauchySeq (fun n => f (φ n) x) := by
  let g : ℕ → Icc (-M) M × (ℚ → Icc (0:ℝ) 1) :=
    fun n => (⟨_,abs_le.mp (hu n)⟩,fun r => ⟨_,hf n r⟩)
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq g
  have hc₀ := ((continuous_subtype_val.tendsto a.1).comp ((continuous_fst.tendsto a).comp ha)).cauchySeq
  refine ⟨φ,hφ,hc₀,?_⟩
  intro x
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  have hp : 0 < L+1 := by linarith
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show x < x+δ/4/(L+1) by
    exact lt_add_of_pos_right _ (by positivity))
  have hsmall : L * |x-r| < δ/4 := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hr)]
    have h := (lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add'.mpr hr'))
    nlinarith only [hr,h]
  have hc := ((continuous_subtype_val.tendsto (a.2 r)).comp (tendsto_pi_nhds.mp ((continuous_snd.tendsto a).comp ha) r)).cauchySeq
  change CauchySeq (fun n => f (φ n) r) at hc
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (δ/2) (half_pos hδ)
  refine ⟨N,fun i hi j hj => ?_⟩
  refine (dist_triangle4_left (f (φ i) r) (f (φ j) r) _ _).trans_lt
    (lt_of_lt_of_le (add_lt_add (hN i hi j hj) (add_lt_add ?_ ?_))
      (show δ/2 + (δ/4+δ/4) ≤ δ by linarith))
  · rw [dist_comm,Real.dist_eq]
    exact (hl _ _ _).trans_lt hsmall
  · rw [dist_comm,Real.dist_eq]
    exact (hl _ _ _).trans_lt hsmall


theorem cauchy_data (ht : TightD (range u)) (he : CauchySeq (fun n => field (u n)))
    (hf : ∀ᵐ z, CauchySeq (fun n => density (u n) z)) :
    CauchySeq u := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at he ⊢
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hq : 0 < δ/4 := by positivity
  obtain ⟨R,_,hr⟩ := ht _ hq
  let g (k : ℕ × ℕ) (z : ℝ) := |density (u k.1) z - density (u k.2) z|
  have hi (k : ℕ × ℕ) : Integrable (g k) := (difference_integrable _ _).abs
  have hlim : Tendsto (fun k => ∫ z in Icc (-R) R, g k z) atTop (𝓝 0) := by
    have : (∫ _z in Icc (-R) R, (0:ℝ)) = 0 := integral_zero _ _
    rw [← this]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun k => (hi k).integrableOn.aestronglyMeasurable) ?_
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
    · refine Eventually.of_forall fun k => ae_restrict_of_ae ?_
      filter_upwards [(u k.1).property.1,(u k.2).property.1] with z hz hz'
      unfold g
      rw [Real.norm_eq_abs,abs_abs,density,density,abs_le]
      constructor <;> linarith only [hz.1,hz.2,hz'.1,hz'.2]
    · apply ae_restrict_of_ae
      filter_upwards [hf] with z hz
      simpa only [Real.dist_eq] using cauchySeq_iff_tendsto_dist_atTop_0.mp hz
  filter_upwards [hlim.eventually_lt_const hq,he.eventually_lt_const hq] with k hk hke
  have hb : (∫ z in (Icc (-R) R)ᶜ, g k z) ≤ δ/4+δ/4 := by
    refine le_trans ?_ (add_le_add (hr _ (mem_range_self k.1)) (hr _ (mem_range_self k.2)))
    unfold farMass
    rw [← integral_add (excess_integrable _).abs.integrableOn
      (excess_integrable _).abs.integrableOn]
    exact integral_mono (hi k).integrableOn
      ((excess_integrable _).abs.add (excess_integrable _).abs).integrableOn
      fun z => by simpa only [abs_sub_comm (step z),g] using
        abs_sub_le (density (u k.1) z) (step z) (density (u k.2) z)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_data,← Real.dist_eq,
    ← integral_add_compl measurableSet_Icc (hi k)]
  exact (add_lt_add (add_lt_add_of_lt_of_le hk hb) hke).trans_le (by linarith)


theorem TightD.compact {s : Set (D d)} (h : TightD s) (hM : ∀ q ∈ s, |field q| ≤ M)
    (hL : 0 ≤ L) (hreg : ∀ q ∈ s, ∃ v : ℝ → ℝ, v =ᵐ[volume] density q ∧
      (∀ x, v x ∈ Icc (0:ℝ) 1) ∧ ∀ x y, |v x - v y| ≤ L * |x-y|) :
    IsCompact (closure s) := by
  have := completeD d
  apply compact_closure_of_cauchy
  intro u hu
  choose v hv hb hl using fun n => hreg (u n) (hu n)
  obtain ⟨φ,hφ,he,hf⟩ := compact_values (fun n => hM _ (hu n)) hb hL hl
  refine ⟨φ,hφ,cauchy_data (h.mono (range_subset_iff.mpr fun n => hu (φ n))) he ?_⟩
  filter_upwards [ae_all_iff.mpr hv] with z hz
  change CauchySeq (fun n => density (u (φ n)) z)
  simp_rw [← hz]
  exact hf z

end PeriodicFronts

