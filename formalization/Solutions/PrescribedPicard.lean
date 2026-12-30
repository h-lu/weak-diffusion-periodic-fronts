module
public import Solutions.HeatSegment
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prescribed continuous field

Only the scalar component is prescribed. Its finite-interval bound gives
a global Lipschitz constant for the density flux on that interval, with
no bound on the size of the density in L¹.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology NNReal
set_option autoImplicit false
variable {ε L B T A t : ℝ} {q p : Ambient} {Q P : ℝ → Ambient} {E : ℝ → ℝ}

theorem fixedField_weight (hε : 0 < ε) (hT : 0 ≤ T) (hE : ContinuousOn E (Icc 0 T)) :
    ∃ L B : ℝ, (∀ t ∈ Icc 0 T, |E t| ≤ L) ∧ 0 < B ∧ ∀ t ∈ Icc 0 T,
      (∫ r in Ioo 0 t, linearLoss ε L (t-r) * exp (-(B*(t-r)))) ≤ 1/2 := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  have h₀ := (norm_nonneg _).trans (hL _ (left_mem_Icc.mpr hT))
  have hk : IntegrableOn (linearLoss ε L) (Ioo 0 T) :=
    (root_int hT (heatCost ε)).1.mul_const _
  have hn : ∀ s : ℝ, 0 < s → 0 ≤ linearLoss ε L s := by
    intro s hs
    have := heatCost_pos hε
    unfold linearLoss
    positivity
  obtain ⟨B,hB,hb⟩ := small_weight hk hn (by norm_num : (0 : ℝ) < 1/2)
  exact ⟨L,B,fun _ ht => by rw [← Real.norm_eq_abs]; exact hL _ ht,hB,hb⟩

theorem fixedField_source (hε : 0 < ε) (ht : 0 ≤ t)
    (hc : ContinuousOn Q (Icc 0 t)) (hd : ContinuousOn P (Icc 0 t))
    (he : ∀ r ∈ Icc 0 t, (Q r).snd = (P r).snd)
    (hl : ∀ r ∈ Icc 0 t, |(Q r).snd| ≤ L) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : (∫ r in Ioo 0 t, linearLoss ε L (t-r) * exp (-(B*(t-r)))) ≤ 1/2)
    (ha : ∀ r ∈ Icc 0 t, dist (Q r).fst (P r).fst ≤ A * exp (B*r)) :
    dist (sourceL ε t Q) (sourceL ε t P) ≤ 1/2 * (A * exp (B*t)) := by
  have hq := heatForcing_integrable hε ht hc
  have hp := heatForcing_integrable hε ht hd
  have hk : IntegrableOn (fun r => linearLoss ε L (t-r)) (Ioo 0 t) :=
    (singular_scaled ht (heatCost ε)).1.mul_const _
  rw [dist_eq_norm, sourceL, sourceL, ← integral_sub hq hp]
  refine (norm_integral_le_integral_norm _).trans ((volterra_bound (k := linearLoss ε L)
    (D₀ := A) hB hk (hq.integrable.sub hp).norm ?_).trans
      (mul_le_mul_of_nonneg_right hb (by positivity)))
  intro r hr
  have hm := Ioo_subset_Icc_self hr
  have hL := (abs_nonneg _).trans (hl r hm)
  have := heatCost_pos hε
  rw [Pi.sub_apply, ← dist_eq_norm, linearLoss, mul_assoc _ (7*L)]
  refine (heatForcing_dist hε (sub_pos.mpr hr.2) _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [advect,advect,← he _ hm,dist_smul₀,Real.norm_eq_abs,F,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hl _ hm) (by norm_num))
    ((current_contract _ _).trans (ha _ hm)) dist_nonneg (by positivity)

theorem HeatSegment.unique (hQ : HeatSegment ε q Q T) (hP : HeatSegment ε q P T)
    (hε : 0 < ε) (he : ∀ r ∈ Icc 0 T, (Q r).snd = (P r).snd) :
    EqOn Q P (Icc 0 T) := by
  intro t ht
  have hT := ht.1.trans ht.2
  have hc := (WithLp.continuous_fst 1 L1 ℝ).comp_continuousOn hQ.1
  have hd := (WithLp.continuous_fst 1 L1 ℝ).comp_continuousOn hP.1
  obtain ⟨L,B,hL,hB,hb⟩ := fixedField_weight hε hT
    ((WithLp.continuous_snd 1 L1 ℝ).comp_continuousOn hQ.1)
  have H : ∀ r ∈ Icc 0 T, dist (Q r).fst (P r).fst ≤ 2 * 0 * exp (B*r) := by
    refine exp_control hT hB.le (fun r hr => (hc r hr).tendsto.dist (hd r hr))
      (fun _ _ => dist_nonneg) ?_
    intro A hA ha r hr
    have hi := Icc_subset_Icc_right (b := (0:ℝ)) hr.2
    rw [← dist_sub_right (Q r).fst (P r).fst refExcess, hQ.2 _ hr, hP.2 _ hr,
      dist_add_left, zero_add]
    exact fixedField_source hε hr.1 (hQ.mono hr.2).1 (hP.mono hr.2).1
      (fun _ h => he _ (hi h)) (fun _ h => hL _ (hi h)) hB.le hA (hb _ hr)
      (fun _ h => ha _ (hi h))
  apply WithLp.ofLp_injective 1
  exact Prod.ext (show (Q t).fst = (P t).fst by simpa using H t ht) (he t ht)

def chooseField (E : ℝ → ℝ) (Q : ℝ → Ambient) (t : ℝ) : Ambient :=
  WithLp.toLp 1 ((Q t).fst, E t)

theorem chooseField_cont (hE : ContinuousOn E (Icc 0 T)) (hc : ContinuousOn Q (Icc 0 T)) :
    ContinuousOn (chooseField E Q) (Icc 0 T) :=
  (WithLp.prod_continuous_toLp 1 L1 ℝ).comp_continuousOn
    (((WithLp.continuous_fst 1 L1 ℝ).comp_continuousOn hc).prodMk hE)

def fieldPicard (hε : 0 < ε) (hT : 0 ≤ T) (hE : ContinuousOn E (Icc 0 T)) (B : ℝ)
    (q : Ambient) (u : Segments T) : Segments T :=
  let Q := chooseField E (expandPath hT B u)
  let P := chooseField E (advance ε 1 q Q)
  ⟨fun t => exp (-(B*t.val)) • P t.val,
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).smul
      (chooseField_cont hE (advance_cont hε hT 1 q
        (chooseField_cont hE (expandPath_cont hT B u).continuousOn))).domRestrict)⟩

theorem fieldPicard_contracts (hε : 0 < ε) (hT : 0 ≤ T) (hE : ContinuousOn E (Icc 0 T))
    (q : Ambient) : ∃ B : ℝ, 0 < B ∧ ContractingWith (1/2 : ℝ≥0) (fieldPicard hε hT hE B q) := by
  obtain ⟨L,B,hL,hB,hb⟩ := fixedField_weight hε hT hE
  refine ⟨B,hB,by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  let Q := chooseField E (expandPath hT B u)
  let P := chooseField E (expandPath hT B v)
  have hi := Icc_subset_Icc_right (b := (0:ℝ)) t.property.2
  have hq : ContinuousOn Q (Icc 0 T) := chooseField_cont hE (expandPath_cont _ _ _).continuousOn
  have hp : ContinuousOn P (Icc 0 T) := chooseField_cont hE (expandPath_cont _ _ _).continuousOn
  have ha : ∀ r ∈ Icc 0 t.val, dist (Q r).fst (P r).fst ≤ dist u v * exp (B*r) := by
    intro r _
    refine le_trans (b := dist (expandPath hT B u r) (expandPath hT B v r)) ?_ ?_
    · rw [ambient_dist]
      exact le_add_of_nonneg_right (abs_nonneg _)
    rw [expandPath, expandPath, dist_smul₀, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le
  have h := fixedField_source hε t.property.1 (hq.mono hi) (hp.mono hi)
    (fun _ _ => rfl) (fun r hr => hL r (hi hr)) hB.le dist_nonneg (hb _ t.property) ha
  change dist (exp (-(B*t.val)) • chooseField E (advance ε 1 q Q) t)
    (exp (-(B*t.val)) • chooseField E (advance ε 1 q P) t) ≤ _
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_neg,inv_mul_le_iff₀ (exp_pos _),
    ambient_dist]
  simp only [chooseField,advance,WithLp.toLp_fst,WithLp.toLp_snd,sub_self,abs_zero,add_zero,
    dist_add_left,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact h.trans (le_of_eq (by ring))

theorem prescribed_segment (hε : 0 < ε) (hT : 0 ≤ T) (hE : ContinuousOn E (Icc 0 T))
    (q : Ambient) : ∃ Q : ℝ → Ambient, HeatSegment ε q Q T ∧
      ∀ t ∈ Icc 0 T, (Q t).snd = E t := by
  obtain ⟨B,_,hc⟩ := fieldPicard_contracts hε hT hE q
  let u := ContractingWith.fixedPoint _ hc
  have hu : fieldPicard hε hT hE B q u = u := hc.fixedPoint_isFixedPt
  let P := expandPath hT B u
  let Q := chooseField E P
  refine ⟨Q,⟨chooseField_cont hE (expandPath_cont hT B u).continuousOn,?_⟩,fun _ _ => rfl⟩
  intro r hr
  have he : P r = chooseField E (advance ε 1 q Q) r := by
    have hv := congrArg (fun v : Segments T => v ⟨r,hr⟩) hu
    change exp (-(B*r)) • chooseField E (advance ε 1 q Q) r = u ⟨r,hr⟩ at hv
    rw [show P r = exp (B*r) • u (projIcc 0 T hT r) from rfl, projIcc_of_mem _ hr, ← hv,
      exp_neg,smul_inv_smul₀ (exp_pos _).ne']
  change (P r).fst - refExcess = _
  rw [he]
  simp only [chooseField,advance,WithLp.toLp_fst,add_sub_cancel_left]

theorem prescribed_ambient (hε : 0 < ε) (hE : ContinuousOn E (Ici 0)) (q : Ambient) :
    ∃ Q : ℝ → Ambient, (∀ T : ℝ, 0 ≤ T → HeatSegment ε q Q T) ∧
      ∀ t ∈ Ici (0 : ℝ), (Q t).snd = E t := by
  have h : ∀ T : ℝ, 0 ≤ T → ∃ Q : ℝ → Ambient,
      HeatSegment ε q Q T ∧ ∀ t ∈ Icc 0 T, (Q t).snd = E t :=
    fun _ hT => prescribed_segment hε hT (hE.mono Icc_subset_Ici_self) q
  choose! P hp he using h
  let Q := fun t => P t t
  refine ⟨Q,?_,fun t ht => he t ht _ (right_mem_Icc.mpr ht)⟩
  intro T hT
  have hq : EqOn Q (P T) (Icc 0 T) := by
    intro t ht
    exact (hp t ht.1).unique ((hp T hT).mono ht.2) hε
      (fun r hr => (he t ht.1 _ hr).trans (he T hT r (Icc_subset_Icc_right ht.2 hr)).symm)
      (right_mem_Icc.mpr ht.1)
  refine ⟨(hp _ hT).1.congr hq, fun t ht => ?_⟩
  have hs : sourceL ε t Q = sourceL ε t (P T) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact congrArg (heatForcing ε (t-r)) (hq (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hr)))
  rw [hq ht, hs]
  exact (hp T hT).2 _ ht

end PeriodicFronts
