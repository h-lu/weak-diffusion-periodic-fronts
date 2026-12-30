module
public import Solutions.Volterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness for all continuous mild paths

No spatial regularity is used for either path. The local Lipschitz estimate
also gives a contraction estimate for the construction of the trajectories.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t T M B A : ℝ} {q p : Ambient} {Q P : ℝ → Ambient}

def freeL (ε t : ℝ) (q : Ambient) : L1 :=
  if t = 0 then q.fst - refExcess else initialL ε t q

def advance (ε η : ℝ) (q : Ambient) (Q : ℝ → Ambient) (t : ℝ) : Ambient :=
  WithLp.toLp 1 (refExcess + (freeL ε t q + sourceL ε t Q),
    q.snd + η⁻¹ * ∫ r in Ioo 0 t, drive (Q r))

@[simp] theorem advance_zero (ε η : ℝ) (q : Ambient) (Q : ℝ → Ambient) :
    advance ε η q Q 0 = q := by
  apply WithLp.ofLp_injective 1
  simp [advance, freeL, sourceL]
  rfl

theorem law_iff_advance (hη : 0 < η) (ht : 0 < t) :
    integralLaw ε η q Q t ↔ Q t = advance ε η q Q t := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  change _ ↔ (Q t).fst = refExcess + (freeL ε t q + sourceL ε t Q) ∧
    (Q t).snd = q.snd + η⁻¹ * ∫ r in Ioo 0 t, drive (Q r)
  unfold integralLaw freeL
  rw [ite_eq_right ht.ne', sub_eq_iff_eq_add', mul_comm η, ← eq_div_iff hη.ne',
    sub_eq_iff_eq_add', div_eq_inv_mul]

def lossKernel (ε η M s : ℝ) :=
  heatCost ε / √s * (7*M) + η⁻¹ * (7 + 30*(M+1)^2)

theorem lossKernel_nn (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M) (s : ℝ) :
    0 ≤ lossKernel ε η M s := by
  unfold lossKernel
  have := heatCost_pos hε
  positivity

theorem lossKernel_int (ε η M : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (lossKernel ε η M) (Ioo 0 t) := by
  exact (((root_int ht (heatCost ε)).1).mul_const _).add
    (integrableOn_const (measure_Ioo_lt_top.ne))

theorem lossKernel_small (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T,
      (∫ r in Ioo 0 t, lossKernel ε η M (t-r) * exp (-(B*(t-r)))) ≤ 1/4 :=
  small_weight (lossKernel_int ε η M hT) (fun s _ => lossKernel_nn hε hη hM s) (by norm_num)

theorem drive_int (hQ : ContinuousOn Q (Icc 0 t)) :
    IntegrableOn (fun r => drive (Q r)) (Ioo 0 t) :=
  (continuous_drive.comp_continuousOn hQ).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem freeL_dist (hε : 0 < ε) (ht : 0 ≤ t) (q p : Ambient) :
    dist (freeL ε t q) (freeL ε t p) ≤ dist q.fst p.fst := by
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht, freeL]
  · simp only [freeL, ite_eq_right ht.ne', initialL]
    simpa only [heatL_norm hε ht, one_mul, dist_sub_right] using
      convL_dist (heatL ε t) (q.fst - refExcess) (p.fst - refExcess)

/-- The integral on the right is over the actual differences of the two
forcing terms. It is well-defined even at a rough initial state. -/
theorem advance_prebound (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hP : ContinuousOn P (Icc 0 t)) (q p : Ambient) :
    dist (advance ε η q Q t) (advance ε η p P t) ≤ dist q p +
      ∫ r in Ioo 0 t, ‖heatForcing ε (t-r) (Q r) - heatForcing ε (t-r) (P r)‖ +
        η⁻¹ * |drive (Q r) - drive (P r)| := by
  have hs := heatForcing_integrable hε ht hQ
  have hs' := heatForcing_integrable hε ht hP
  have hd := drive_int hQ
  have hd' := drive_int hP
  have hi : dist (sourceL ε t Q) (sourceL ε t P) ≤
      ∫ r in Ioo 0 t, ‖heatForcing ε (t-r) (Q r) - heatForcing ε (t-r) (P r)‖ := by
    rw [dist_eq_norm, sourceL, sourceL, ← integral_sub hs hs']
    exact norm_integral_le_integral_norm _
  have hj : dist (η⁻¹ * ∫ r in Ioo 0 t, drive (Q r)) (η⁻¹ * ∫ r in Ioo 0 t, drive (P r)) ≤
      ∫ r in Ioo 0 t, η⁻¹ * |drive (Q r) - drive (P r)| := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hη),
      ← integral_sub hd hd', integral_const_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hη).le
  rw [ambient_dist, ambient_dist, integral_add (f := fun r => ‖heatForcing ε (t-r) (Q r) - heatForcing ε (t-r) (P r)‖)
    (g := fun r => η⁻¹ * |drive (Q r) - drive (P r)|)
    (hs.integrable.sub hs').norm ((hd.integrable.sub hd').abs.const_mul η⁻¹),
    add_add_add_comm, ← Real.dist_eq, ← Real.dist_eq]
  simp only [advance, WithLp.toLp_fst, WithLp.toLp_snd, dist_add_left]
  exact add_le_add (dist_add_add_le_of_le (freeL_dist hε ht q p) hi)
    (dist_add_add_le_of_le le_rfl hj)


theorem advance_dist (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hP : ContinuousOn P (Icc 0 t))
    (hq : ∀ r ∈ Icc 0 t, ‖Q r‖ ≤ M) (hp : ∀ r ∈ Icc 0 t, ‖P r‖ ≤ M)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : (∫ r in Ioo 0 t, lossKernel ε η M (t-r) * exp (-(B*(t-r)))) ≤ 1/4)
    (ha : ∀ r ∈ Icc 0 t, dist (Q r) (P r) ≤ A * exp (B*r)) (q p : Ambient) :
    dist (advance ε η q Q t) (advance ε η p P t) ≤ dist q p + 1/4 * (A * exp (B*t)) := by
  refine (advance_prebound hε hη ht hQ hP q p).trans (add_le_add_right ?_ _)
  have h₁ := (heatForcing_integrable hε ht hQ).integrable.sub (heatForcing_integrable hε ht hP)
  have h₂ := (drive_int hQ).integrable.sub (drive_int hP)
  refine le_trans (volterra_bound (D₀ := A) hB
    (reverse_time_int ht (lossKernel_int ε η M ht))
    (h₁.norm.add (h₂.abs.const_mul η⁻¹)) ?_)
    (mul_le_mul_of_nonneg_right hb (by positivity))
  intro r hr
  have hr' := Ioo_subset_Icc_self hr
  have hm := (norm_nonneg _).trans (hq r hr')
  rw [← dist_eq_norm, lossKernel, add_mul, mul_assoc _ (7*M), mul_assoc η⁻¹]
  refine add_le_add ((heatForcing_dist hε (sub_pos.mpr hr.2) _ _).trans ?_)
    (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hη).le)
  · have := heatCost_pos hε
    exact mul_le_mul_of_nonneg_left ((advect_lip (hq r hr') (hp r hr')).trans
      (mul_le_mul_of_nonneg_left (ha r hr') (by positivity))) (by positivity)
  · exact (drive_lip (hq r hr') (hp r hr')).trans
      (mul_le_mul_of_nonneg_left (ha r hr') (by positivity))


/-- On a fixed finite time interval, a solution in ambient coordinates to the
extended system. There is no restriction on its mass, positivity or size. -/
def OnSegment (ε η : ℝ) (q : Ambient) (Q : ℝ → Ambient) (T : ℝ) : Prop :=
  ContinuousOn Q (Icc 0 T) ∧ EqOn Q (advance ε η q Q) (Icc 0 T)

theorem OnSegment.mono {t : ℝ} (h : OnSegment ε η q Q T) (ht : t ≤ T) :
    OnSegment ε η q Q t :=
  ⟨h.1.mono (Icc_subset_Icc_right ht), h.2.mono (Icc_subset_Icc_right ht)⟩

theorem OnSegment.zero (h : OnSegment ε η q Q T) (hT : 0 ≤ T) : Q 0 = q :=
  (h.2 (left_mem_Icc.mpr hT)).trans (advance_zero _ _ _ _)

theorem OnSegment.law (h : OnSegment ε η q Q T) (hη : 0 < η) (ht : t ∈ Ioc 0 T) :
    integralLaw ε η q Q t := (law_iff_advance hη ht.1).mpr (h.2 (Ioc_subset_Icc_self ht))

theorem OnSegment.conservation (h : OnSegment ε η q Q T) (hε : 0 < ε) (hη : 0 < η)
    (ht : t ∈ Icc 0 T) : (∫ x, (Q t).fst x) = ∫ x, q.fst x := by
  rcases ht.1.eq_or_lt with h0|h0
  · rw [← h0, h.zero (ht.1.trans ht.2)]
  exact heat_conservation hε h0 (h.mono ht.2).1 (h.law hη ⟨h0, ht.2⟩).1

theorem mild_iff_segments (hε : 0 < ε) (hη : 0 < η) (q : D d) (Y : ℝ → D d) :
    Mild ε η q Y ↔ ∀ T : ℝ, 0 ≤ T → OnSegment ε η q.val (ambientPath Y) T := by
  rw [mild_iff_law hε]
  constructor
  · rintro ⟨h0, hc, he⟩ T _
    refine ⟨ambientPath_cont (hc.mono Icc_subset_Ici_self), fun t ht => ?_⟩
    rcases ht.1.eq_or_lt with h|h
    · rw [← h, advance_zero, ambientPath, h0]
    exact (law_iff_advance hη h).mp (he t h)
  intro h
  refine ⟨Subtype.ext ((h 0 le_rfl).zero le_rfl), ?_,
    fun t ht => (h t ht.le).law hη ⟨ht, le_rfl⟩⟩
  intro t ht
  have hl := (h (t+1) (by linarith [show 0 ≤ t from ht])).1 t ⟨ht, by linarith⟩
  apply tendsto_subtype_rng.mpr
  apply hl.mono_of_mem_nhdsWithin (s := Ici 0)
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show t < t+1 by linarith)))


theorem segment_dist (hε : 0 < ε) (hη : 0 < η) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q p : Ambient) (Q P : ℝ → Ambient),
      OnSegment ε η q Q T → OnSegment ε η p P T →
      (∀ r ∈ Icc 0 T, ‖Q r‖ ≤ M) → (∀ r ∈ Icc 0 T, ‖P r‖ ≤ M) →
      ∀ t ∈ Icc 0 T, dist (Q t) (P t) ≤ 2 * dist q p * exp (B*t) := by
  obtain ⟨B, hB, hb⟩ := lossKernel_small hε hη hM hT
  refine ⟨B, hB, ?_⟩
  intro q p Q P hQ hP hq hp
  refine exp_control hT hB.le (fun r hr => (hQ.1 r hr).tendsto.dist (hP.1 r hr))
    (fun _ _ => dist_nonneg) ?_
  intro A hA ha t ht
  have hs := Icc_subset_Icc_right (b := (0 : ℝ)) ht.2
  rw [hQ.2 ht, hP.2 ht]
  refine (advance_dist hε hη ht.1 (hQ.mono ht.2).1 (hP.mono ht.2).1
    (fun r hr => hq r (hs hr)) (fun r hr => hp r (hs hr))
    hB.le hA (hb t ht) (fun r hr => ha r (hs hr)) q p).trans ?_
  gcongr
  norm_num

theorem OnSegment.unique (hε : 0 < ε) (hη : 0 < η)
    (hQ : OnSegment ε η q Q T) (hP : OnSegment ε η q P T) : EqOn Q P (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ.1
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hP.1
  intro t ht
  have hm : 0 ≤ max M N := ((norm_nonneg _).trans (hM t ht)).trans (le_max_left _ _)
  obtain ⟨B, _, hb⟩ := segment_dist hε hη (ht.1.trans ht.2) hm
  have h := hb q q Q P hQ hP (fun r hr => (hM r hr).trans (le_max_left _ _))
    (fun r hr => (hN r hr).trans (le_max_right _ _)) t ht
  simpa using h

/-- Uniqueness in exactly the class of rough competitors quantified in WellPosed. -/
theorem mild_unique (hε : 0 < ε) (hη : 0 < η) {q : D d} {Y Z : ℝ → D d}
    (hY : Mild ε η q Y) (hZ : Mild ε η q Z) : EqOn Y Z (Ici 0) := by
  intro t ht
  have hy := (mild_iff_segments hε hη q Y).mp hY t ht
  have hz := (mild_iff_segments hε hη q Z).mp hZ t ht
  exact Subtype.ext (hy.unique hε hη hz (right_mem_Icc.mpr ht))

theorem solves_unique (hε : 0 < ε) (hη : 0 < η) {q : D d} {Y Z : ℝ → X d}
    (hY : Solves ε η q Y) (hZ : Solves ε η q Z) : EqOn Y Z (Ioi 0) := by
  intro t ht
  have hu := mild_unique hε hη hY.1 hZ.1 (mem_Ici.mpr (mem_Ioi.mp ht).le)
  exact base_injective (by simpa [fromTrace, (mem_Ioi.mp ht).ne'] using hu)

end PeriodicFronts
