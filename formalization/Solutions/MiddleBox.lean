module
public import Solutions.CentreBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform spatial bounds near the middle intersection
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C δ : ℝ}

def middleRadius (d : ℝ) := 4 + 4*|d|
def middleTol (d : ℝ) := min centreTol ((sZero-floorS d)/2)
def middleSep (d : ℝ) := (sZero-floorS d) / (20*middleRadius d)
def middleCap (d : ℝ) := 995000 + 1/|d|
def middleConst (d : ℝ) := max (5 * middleRadius d) (2 * middleCap d / middleSep d)

theorem middleRadius_large (d : ℝ) : 4 ≤ middleRadius d := by
  unfold middleRadius
  linarith only [abs_nonneg d]

theorem middleTol_pos (hS : floorS d < sZero) : 0 < middleTol d :=
  lt_min (by norm_num [centreTol]) (half_pos (sub_pos.mpr hS))

theorem middleSep_pos (hS : floorS d < sZero) : 0 < middleSep d := by
  have hh : 0 < middleRadius d := by linarith [middleRadius_large d]
  exact div_pos (sub_pos.mpr hS) (by positivity)

theorem middleCap_large (d : ℝ) : 1 ≤ middleCap d := by
  unfold middleCap
  linarith only [show 0 ≤ 1/|d| by positivity]

theorem middleConst_large (d : ℝ) : 1 ≤ middleConst d :=
  le_trans (by linarith only [middleRadius_large d] : 1 ≤ 5*middleRadius d) (le_max_left _ _)

structure MiddleBox (ε η : ℝ) (K : Set (X d)) (a b C : ℝ) : Prop extends MiddleRange ε η K a b where
  large : 1 ≤ C
  width : 0 < b-a
  pressure : ∀ p ∈ K, ∀ y ∈ openLevels, B y / C ≤ stateP p y ∧ stateP p y ≤ C*B y
  sep : ∀ p ∈ K, 1/C ≤ B (stateZ p)

theorem Invariant.cap_estimate (h : Invariant ε η K)
    (hδ : ∀ p ∈ K, |stateSensor p - sZero| ≤ centreTol) (hp : p ∈ K) :
    stateP p (stateZ p) ≤ middleCap d := by
  by_cases hd : d = 0
  · subst d
    have he : stateZ p = 0 := by
      obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
      rw [hn.stateZ_eq,crossLevel,abs_zero,hn.level_zero]
    rw [he]
    exact (h.centre_bound hδ hp).trans (by norm_num [middleCap])
  have ha := abs_pos.mpr hd
  have hq : stateQ p (stateZ p) = |d| :=
    (h.level_inc hp).injective (h.level_stateQ hp (levels_open (h.stateZ_mem hp)))
  have hu := h.pressure_tail hp (levels_open (h.stateZ_mem hp))
  rw [hq,abs_abs,mul_comm] at hu
  exact ((le_div_iff₀ ha).mpr hu).trans (le_add_of_nonneg_left (by norm_num))

theorem Invariant.middle_spatial (h : Invariant ε η K) (hS : floorS d < sZero)
    (hm : Middle K δ) (hδ : δ ≤ middleTol d) :
    (∀ p ∈ K, ∀ y ∈ openLevels, B y / middleConst d ≤ stateP p y) ∧
    (∀ p ∈ K, 1/middleConst d ≤ B (stateZ p)) ∧
    ∀ p ∈ K, pressureRatio p (stateZ p) ≤ middleConst d/2 := by
  have hs (p : X d) (hp : p ∈ K) : |stateSensor p - sZero| ≤ δ :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hm p hp)
  obtain ⟨hu,hl⟩ := le_min_iff.mp hδ
  have hr (p : X d) (hp : p ∈ K) : stateR p ≤ middleRadius d := by
    have hb := (abs_le.mp (hs p hp)).2
    norm_num [sZero,R] at hb
    norm_num [centreTol] at hu
    unfold middleRadius
    linarith only [h.radius_bound hp,hb,hu]
  have hC : 0 < middleConst d := lt_of_lt_of_le one_pos (middleConst_large d)
  have hh : 0 < middleRadius d := by linarith [middleRadius_large d]
  have hb (p : X d) (hp : p ∈ K) : 2*middleCap d ≤ middleConst d*B (stateZ p) := by
    have ha : middleSep d ≤ B (stateZ p) := by
      obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
      rw [middleSep,div_le_iff₀ (by positivity : 0<20*middleRadius d),hn.stateZ_eq]
      have hv := h.sensor_sep hr hp hn
      change stateSensor (Y 0) - floorS d ≤ _ at hv
      linarith only [(abs_le.mp (hs _ hp)).1,hl,hv]
    have hu' : 2*middleCap d/middleSep d ≤ middleConst d := le_max_right _ _
    exact ((div_le_iff₀ (middleSep_pos hS)).mp hu').trans
      (mul_le_mul_of_nonneg_left ha hC.le)
  refine ⟨?_,fun p hp => (div_le_iff₀ hC).mpr (by
    linarith only [middleCap_large d,hb _ hp]),?_⟩
  · intro p hp y hy
    rw [stateP_eq _ hy,div_le_div_iff₀ hC (h.stateV_pos hp hy),one_mul]
    exact (h.weighted_slope_bound hr hp hy).trans (le_max_left _ _)
  intro p hp
  rw [pressureRatio,div_le_iff₀ (B_pos (levels_open (h.stateZ_mem hp)))]
  linarith only [hb _ hp,h.cap_estimate (fun q hq => (hs _ hq).trans hu) hp]

theorem MiddleRange.box (h : MiddleRange ε η K a b) (hS : floorS d < sZero)
    (hm : Middle K δ) (hδ : δ ≤ middleTol d) (hab : a < b)
    (ha : ∃ p ∈ K, scaledDrift ε p = a) (hb : ∃ q ∈ K, scaledDrift ε q = b) :
    MiddleBox ε η K a b (middleConst d) := by
  obtain ⟨hv,hs,hc⟩ := h.middle_spatial hS hm hδ
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  obtain ⟨u,hu,hmin⟩ := h.compact.exists_isMaxOn ⟨_,hp⟩ (stateSensor_cont _).continuousOn
  have h₁ := h.reverse_order hp hu (e := -1) (by norm_num)
    (by simpa only [neg_one_mul,neg_le_neg_iff] using (show
      -(stateSensor u) ≤ -(stateSensor p) from neg_le_neg (hmin hp)))
  have h₂ := h.drift_le hq hc
  have h₃ : 0 ≤ scaledDrift ε u := by
    obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hu
    have ht : IsLocalMax (sensor Y) 0 := Eventually.of_forall fun t => hmin (hY.2 t).1
    have hg := ht.hasDerivAt_eq_zero (hn.sensor_pressure hY.1 h.visc h.relax 0)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (mul_pos
      (by norm_num) h.visc).ne')
    exact (pos_of_mul_pos_right (he ▸ h.stateP_pos hu (levels_open (h.stateZ_mem hu)))
      (B_pos (levels_open (h.stateZ_mem hu))).le).le
  have h₄ := mul_le_mul_of_nonneg_right h.relaxSmall (sub_nonneg.mpr hab.le)
  have h₅ := mul_nonneg h.relax.le (sub_nonneg.mpr hab.le)
  have h₆ : scaledDrift ε q ≤ middleConst d := by linarith only [h₁,h₂,h₃,h₄,h₅]
  exact ⟨h,middleConst_large _,sub_pos.mpr hab,fun z hz y hy => ⟨hv _ hz _ hy,
    (h.pressure_bounds h.bounds hz hy).2.trans
      (mul_le_mul_of_nonneg_right h₆ (B_pos hy).le)⟩,hs⟩

end PeriodicFronts

