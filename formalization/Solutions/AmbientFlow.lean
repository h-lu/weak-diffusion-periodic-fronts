module
public import Solutions.FieldBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Global trajectories in the signed ambient space

The only remaining extension of the physical equations here is the pointwise
mobility max(n(1−n),0). Neither coordinate of the path is truncated. The
field is controlled by the dissipative cubic, and the L¹ norm by a Volterra
inequality linear in the norm once the field is bounded.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η t T M L B : ℝ} {Q P : ℝ → Ambient} {q p : Ambient}

theorem OnSegment.density_ineq (h : OnSegment ε η q Q T) (hε : 0 < ε) (ht : t ∈ Icc 0 T) :
    ‖(Q t).fst‖ ≤ ‖refExcess‖ + ‖q.fst - refExcess‖ + t * ‖refSource ε‖ +
      ∫ r in Ioo 0 t, heatCost ε / √(t-r) * ‖advect (Q r)‖ := by
  have hc := (continuous_advect.comp_continuousOn (h.mono ht.2).1).norm
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun r => heatCost ε / √(t-r) * ‖advect (Q r)‖) (Ioo 0 t) :=
    (singular_scaled ht.1 (heatCost ε)).1.integrable.mul_bdd (c := C)
      ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hC r (Ioo_subset_Icc_self hr))
  have hi' := integrableOn_const (C := ‖refSource ε‖)
    (measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := t)).ne
  have hs := (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (heatForcing_integrable hε ht.1 (h.mono ht.2).1).norm
      (hi.integrable.add hi') ((ae_restrict_mem measurableSet_Ioo).mono
        fun r hr => heatForcing_norm hε (sub_pos.mpr hr.2) (Q r)))
  have he := integral_add hi hi'
  rw [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left ht.1, smul_eq_mul] at he
  rw [h.2 ht, advance, WithLp.toLp_fst]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add (freeL_norm hε ht.1 q) (hs.trans he.le)))).trans ?_)
  linarith

def linearLoss (ε L s : ℝ) := heatCost ε / √s * (7*L)

theorem OnSegment.density_bound (h : OnSegment ε η q Q t) (hε : 0 < ε)
    (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 t, (∫ r in Ioo 0 s, linearLoss ε L (s-r) * exp (-(B*(s-r)))) ≤ 1/2)
    (hL : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ L) :
    ∀ s ∈ Icc 0 t, ‖(Q s).fst‖ ≤
      2 * (‖refExcess‖ + ‖q.fst - refExcess‖ + t * ‖refSource ε‖) * exp (B*s) := by
  have hL' := (abs_nonneg _).trans (hL 0 (left_mem_Icc.mpr ht))
  refine exp_control ht hB ((WithLp.continuous_fst 1 L1 ℝ).comp_continuousOn h.1).norm
    (fun _ _ => norm_nonneg _) ?_
  intro A hA ha s hs
  refine (h.density_ineq hε hs).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))) ?_)
  have hc := continuous_advect.comp_continuousOn (h.mono hs.2).1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.norm
  have hi : IntegrableOn (fun r => heatCost ε / √(s-r) * ‖advect (Q r)‖) (Ioo 0 s) :=
    (singular_scaled hs.1 (heatCost ε)).1.integrable.mul_bdd (c := C)
      ((hc.norm.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hC r (Ioo_subset_Icc_self hr))
  have hk : IntegrableOn (fun r => linearLoss ε L (s-r)) (Ioo 0 s) :=
    (singular_scaled hs.1 (heatCost ε)).1.mul_const _
  refine (volterra_bound (k := linearLoss ε L) (D₀ := A) hB hk hi ?_).trans
    (mul_le_mul_of_nonneg_right (hb s hs) (by positivity))
  intro r hr
  have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le.trans hs.2⟩
  have := heatCost_pos hε
  rw [linearLoss, mul_assoc _ (7*L)]
  refine mul_le_mul_of_nonneg_left ((advect_norm _).trans ?_) (by positivity)
  rw [F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hL r hr') (by norm_num))
    (ha r hr') (norm_nonneg _) (by positivity)


/-- One bound for all initial states in a given ambient ball, and all
subintervals with left endpoint zero. -/
theorem segment_bound (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ambient, ‖q‖ ≤ M → ∀ t ∈ Icc 0 T,
      ∀ Q : ℝ → Ambient, OnSegment ε η q Q t → ‖Q t‖ < C := by
  let D₀ := ‖refExcess‖ + (M + ‖refExcess‖) + T * ‖refSource ε‖
  let L := 2 + M + 4 * D₀ + 7*T
  have hd : 0 ≤ D₀ := by unfold D₀; positivity
  have hL : 0 < L := by unfold L; positivity
  have hk : IntegrableOn (linearLoss ε L) (Ioo 0 T) :=
    (root_int hT (heatCost ε)).1.mul_const _
  have hp : ∀ s : ℝ, 0 < s → 0 ≤ linearLoss ε L s := by
    have := heatCost_pos hε
    intro s hs
    unfold linearLoss
    positivity
  obtain ⟨B,hB,hb⟩ := small_weight hk hp (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨2 * D₀ * exp (B*T) + L, by positivity, ?_⟩
  intro q hq t ht Q hQ
  have h₁ := (ambient_snd_le q).trans hq
  have h₂ := (norm_sub_le q.fst refExcess).trans
    (add_le_add ((ambient_fst_le q).trans hq) le_rfl)
  have h₃ : fieldCap ε T q ≤ L := by
    unfold fieldCap observationBase L D₀
    gcongr
  have h₄ := hQ.field_bound hε hη ht.1 ht.2
  have h₅ := hQ.density_bound hε ht.1 hB.le
    (fun s hs => hb s (Icc_subset_Icc_right ht.2 hs))
    (fun r hr => (h₄ r hr).le.trans h₃) t (right_mem_Icc.mpr ht.1)
  rw [ambient_norm]
  refine add_lt_add_of_le_of_lt (h₅.trans ?_) ((h₄ t (right_mem_Icc.mpr ht.1)).trans_le h₃)
  unfold D₀
  have ht' := ht.2
  gcongr

theorem segment_exists (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T) (q : Ambient) :
    ∃ Q : ℝ → Ambient, OnSegment ε η q Q T := by
  obtain ⟨C,hC,hb⟩ := segment_bound hε hη hT (norm_nonneg q)
  exact segment_of_bound hε hη hT q hC (hb q le_rfl)


/-- Canonical ambient evolution obtained by gluing the unique finite-interval
solutions. For negative time use the constant extension of the initial datum. -/
def ambientFlow (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (t : ℝ) : Ambient :=
  (segment_exists hε hη (le_max_right t 0) q).choose (max t 0)

theorem ambientFlow_segment (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (hT : 0 ≤ T) :
    OnSegment ε η q (ambientFlow hε hη q) T := by
  obtain ⟨Q,hQ⟩ := segment_exists hε hη hT q
  have he : EqOn (ambientFlow hε hη q) Q (Icc 0 T) := by
    intro t ht
    have hz := (segment_exists hε hη (le_max_right t 0) q).choose_spec
    have hv := hz.unique hε hη (hQ.mono (max_le ht.2 hT)) (right_mem_Icc.mpr (le_max_right t 0))
    exact hv.trans (congrArg Q (max_eq_left ht.1))
  refine ⟨hQ.1.congr he, fun t ht => ?_⟩
  exact (he ht).trans ((hQ.2 ht).trans (advance_congr
    (he.symm.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))) _ _ _))

@[simp] theorem ambientFlow_zero (hε : 0 < ε) (hη : 0 < η) (q : Ambient) :
    ambientFlow hε hη q 0 = q :=
  (ambientFlow_segment hε hη q le_rfl).zero le_rfl

theorem ambientFlow_neg (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (ht : t ≤ 0) :
    ambientFlow hε hη q t = q := by
  have he := (segment_exists hε hη (le_max_right t 0) q).choose_spec
  exact (congrArg _ (max_eq_right ht)).trans (he.zero (le_max_right _ _))

theorem ambientFlow_cont (hε : 0 < ε) (hη : 0 < η) (q : Ambient) :
    ContinuousOn (ambientFlow hε hη q) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hi : t ∈ Icc 0 (t+1) := ⟨ht, by linarith⟩
  exact ((ambientFlow_segment hε hη q (ht'.trans hi.2)).1 t hi).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show t < t+1 by linarith))))

theorem ambientFlow_law (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (ht : 0 < t) :
    integralLaw ε η q (ambientFlow hε hη q) t :=
  (ambientFlow_segment hε hη q ht.le).law hη ⟨ht, le_rfl⟩

theorem ambientFlow_mass (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (t : ℝ) :
    (∫ x, (ambientFlow hε hη q t).fst x) = ∫ x, q.fst x := by
  rcases le_total 0 t with ht|ht
  · exact (ambientFlow_segment hε hη q ht).conservation hε hη (right_mem_Icc.mpr ht)
  rw [ambientFlow_neg _ _ _ ht]

theorem segment_uniform_lip (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q p : Ambient) (Q P : ℝ → Ambient),
      OnSegment ε η q Q T → OnSegment ε η p P T → ‖q‖ ≤ M → ‖p‖ ≤ M →
      ∀ t ∈ Icc 0 T, dist (Q t) (P t) ≤ C * dist q p := by
  obtain ⟨L,hL,hl⟩ := segment_bound hε hη hT hM
  obtain ⟨B,hB,hb⟩ := segment_dist hε hη hT hL.le
  refine ⟨2 * exp (B*T), by positivity, ?_⟩
  intro q p Q P hQ hP hq hp t ht
  refine (hb q p Q P hQ hP (fun r hr => (hl q hq r hr Q (hQ.mono hr.2)).le)
    (fun r hr => (hl p hp r hr P (hP.mono hr.2)).le) t ht).trans ?_
  rw [mul_right_comm]
  have := ht.2
  gcongr

theorem ambientFlow_cont_data (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t) :
    Continuous (fun q => ambientFlow hε hη q t) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  obtain ⟨C,hC,hb⟩ := segment_uniform_lip hε hη ht (by positivity : 0 ≤ ‖q‖ + 1)
  refine Metric.continuousAt_iff.mpr ?_
  intro δ hδ
  refine ⟨min 1 (δ/C), by positivity, ?_⟩
  intro p hp
  have ha := lt_min_iff.mp hp
  have hq : ‖q‖ ≤ ‖q‖+1 := by linarith
  have hp' : ‖p‖ ≤ ‖q‖ + 1 := by linarith [norm_sub_norm_le p q, dist_eq_norm p q]
  exact (hb p q _ _ (ambientFlow_segment hε hη p ht) (ambientFlow_segment hε hη q ht)
    hp' hq t (right_mem_Icc.mpr ht)).trans_lt ((lt_div_iff₀' hC).mp ha.2)

end PeriodicFronts
