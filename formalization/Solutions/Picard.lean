module
public import Solutions.History
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence in a ball and a continuation criterion

A radial retraction on the forcing variables allows a global contraction on
the whole space of continuous paths, in exponentially rescaled coordinates.
Everything up to the first exit solves the untruncated integral equation.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology NNReal
set_option autoImplicit false
variable {ε η M B T t : ℝ}

def cutAmbient (M : ℝ) (q : Ambient) := (M / max ‖q‖ M) • q

theorem cutAmbient_of_le (hM : 0 < M) {q : Ambient} (hq : ‖q‖ ≤ M) : cutAmbient M q = q := by
  rw [cutAmbient, max_eq_right hq, div_self hM.ne', one_smul]

theorem cutAmbient_norm (hM : 0 < M) (q : Ambient) : ‖cutAmbient M q‖ ≤ M := by
  have hm := hM.trans_le (le_max_right ‖q‖ M)
  rw [cutAmbient, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le

theorem cutAmbient_lip (hM : 0 < M) (q p : Ambient) :
    dist (cutAmbient M q) (cutAmbient M p) ≤ 2 * dist q p := by
  let A := max ‖q‖ M
  let B := max ‖p‖ M
  have hA : 0 < A := hM.trans_le (le_max_right _ _)
  have hB : 0 < B := hM.trans_le (le_max_right _ _)
  have ha : M / A ≤ 1 := (div_le_one hA).mpr (le_max_right _ _)
  have hb : ‖p‖ / B ≤ 1 := (div_le_one hB).mpr (le_max_left _ _)
  have hc : |B-A| ≤ dist q p := by
    rw [dist_comm, dist_eq_norm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le p q)
  rw [two_mul]
  refine (dist_triangle _ ((M/A) • p) _).trans (add_le_add ?_ ?_)
  · change dist ((M/A) • q) ((M/A) • p) ≤ _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left dist_nonneg ha
  change dist ((M/A) • p) ((M/B) • p) ≤ _
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show M/A - M/B = M/A * (B-A) / B by field_simp,
    abs_div, abs_mul, abs_of_pos (by positivity : 0 < M/A), abs_of_pos hB,
    div_mul_eq_mul_div, mul_div_assoc, mul_assoc (M/A)]
  exact (mul_le_of_le_one_left (by positivity) ha).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hb).trans hc)

theorem cutAmbient_cont (hM : 0 < M) : Continuous (cutAmbient M) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun q p => by
    simpa using cutAmbient_lip hM q p).continuous

abbrev Segments (T : ℝ) := C(↥(Icc 0 T), Ambient)

def expandPath (hT : 0 ≤ T) (B : ℝ) (u : Segments T) (r : ℝ) : Ambient :=
  exp (B*r) • u (projIcc 0 T hT r)

theorem expandPath_cont (hT : 0 ≤ T) (B : ℝ) (u : Segments T) :
    Continuous (expandPath hT B u) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul
    (u.continuous.comp continuous_projIcc)

def trial (hT : 0 ≤ T) (B M : ℝ) (u : Segments T) :=
  cutAmbient M ∘ expandPath hT B u

theorem trial_cont (hT : 0 ≤ T) (B : ℝ) (hM : 0 < M) (u : Segments T) :
    Continuous (trial hT B M u) :=
  (cutAmbient_cont hM).comp (expandPath_cont hT B u)

theorem trial_dist (hT : 0 ≤ T) (B : ℝ) (hM : 0 < M) (u v : Segments T) (r : ℝ) :
    dist (trial hT B M u r) (trial hT B M v r) ≤ 2 * dist u v * exp (B*r) := by
  refine (cutAmbient_lip hM _ _).trans ?_
  rw [expandPath, expandPath, dist_smul₀, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    mul_comm (exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by norm_num)) (exp_pos _).le

def picardMap (hε : 0 < ε) (η : ℝ) (hT : 0 ≤ T) (B : ℝ) (hM : 0 < M)
    (q : Ambient) (u : Segments T) : Segments T :=
  ⟨fun t => exp (-(B*t.val)) • advance ε η q (trial hT B M u) t.val,
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).smul
      (advance_cont hε hT η q (trial_cont hT B hM u).continuousOn).domRestrict)⟩


theorem picard_contracts (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T)
    (hM : 0 < M) (q : Ambient) :
    ∃ B : ℝ, 0 < B ∧ ContractingWith (1/2 : ℝ≥0) (picardMap hε η hT B hM q) := by
  obtain ⟨B,hB,hb⟩ := lossKernel_small hε hη hM.le hT
  refine ⟨B,hB,by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  have hi := advance_dist hε hη t.property.1 (trial_cont hT B hM u).continuousOn
    (trial_cont hT B hM v).continuousOn (fun _ _ => cutAmbient_norm hM _)
    (fun _ _ => cutAmbient_norm hM _) hB.le (by positivity : 0 ≤ 2 * dist u v)
    (hb t t.property) (fun r _ => trial_dist hT B hM u v r) q q
  simp only [picardMap, ContinuousMap.coe_mk, dist_smul₀, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans ?_
  rw [dist_self, zero_add, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  norm_num
  exact le_of_eq (by ring)

theorem cut_exists (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T)
    (hM : 0 < M) (q : Ambient) :
    ∃ Q : ℝ → Ambient, Continuous Q ∧ EqOn Q (advance ε η q (cutAmbient M ∘ Q)) (Icc 0 T) := by
  obtain ⟨B, _, hc⟩ := picard_contracts hε hη hT hM q
  let u := ContractingWith.fixedPoint _ hc
  have hu : picardMap hε η hT B hM q u = u := hc.fixedPoint_isFixedPt
  refine ⟨expandPath hT B u, expandPath_cont hT B u, ?_⟩
  intro r hr
  have hv := congrArg (fun v : Segments T => v ⟨r,hr⟩) hu
  change exp (-(B*r)) • advance ε η q (trial hT B M u) r = u ⟨r,hr⟩ at hv
  conv_lhs => rw [expandPath, projIcc_of_mem _ hr, ← hv, exp_neg, smul_inv_smul₀ (exp_pos _).ne']
  rfl

theorem advance_congr {Q P : ℝ → Ambient} (h : EqOn Q P (Ioo 0 t))
    (ε η : ℝ) (q : Ambient) : advance ε η q Q t = advance ε η q P t := by
  have hf : sourceL ε t Q = sourceL ε t P :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr => congrArg (heatForcing ε (t-r)) (h hr)
  have hd : (∫ r in Ioo 0 t, drive (Q r)) = ∫ r in Ioo 0 t, drive (P r) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hr => congrArg drive (h hr)
  rw [advance, advance, hf, hd]


/-- A bound at the right endpoint, uniform over all shorter intervals,
rules out a first exit. Only values strictly before the endpoint enter the
integral, so an estimate at the potential first exit suffices. -/
theorem segment_of_bound (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T)
    (q : Ambient) (hM : 0 < M)
    (hb : ∀ t ∈ Icc 0 T, ∀ Q : ℝ → Ambient, OnSegment ε η q Q t → ‖Q t‖ < M) :
    ∃ Q : ℝ → Ambient, OnSegment ε η q Q T := by
  obtain ⟨Q,hQ,he⟩ := cut_exists hε hη hT hM q
  have heq : ∀ t ∈ Icc 0 T, (∀ r ∈ Ioo 0 t, ‖Q r‖ < M) → OnSegment ε η q Q t := by
    intro t ht h
    refine ⟨hQ.continuousOn, fun r hr => ?_⟩
    refine (he (Icc_subset_Icc_right ht.2 hr)).trans (advance_congr ?_ _ _ _)
    exact fun s hs => cutAmbient_of_le hM (h s ⟨hs.1, hs.2.trans_le hr.2⟩).le
  refine ⟨Q, heq T (right_mem_Icc.mpr hT) ?_⟩
  intro r hr
  by_contra! h
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).inter_right
    (isClosed_le (continuous_const (y := M)) hQ.norm)
  obtain ⟨t,ht,hm⟩ := hc.exists_isMinOn ⟨r, Ioo_subset_Icc_self hr, h⟩ continuousOn_id
  refine (hb t ht.1 Q (heq t ht.1 ?_)).not_ge ht.2
  intro s hs
  exact lt_of_not_ge fun h' => hs.2.not_ge (hm (a := s) ⟨⟨hs.1.le, hs.2.le.trans ht.1.2⟩, h'⟩)

end PeriodicFronts
