module
public import Solutions.PrescribedPicard
public import Solutions.ClassicalProfiles
import Mathlib.Tactic.Linarith

/-!
# Full physical solutions for a given continuous scalar history
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε η d T a t : ℝ} {E : ℝ → ℝ} {Y Z : ℝ → D d} {q : D d}

theorem prescribed_iff_segments (hε : 0 < ε) :
    Prescribed ε E Y ↔ (∀ t ∈ Ici (0:ℝ), field (Y t) = E t) ∧
      ∀ T : ℝ, 0 ≤ T → HeatSegment ε (Y 0).val (ambientPath Y) T := by
  constructor
  · rintro ⟨hc,he,h⟩
    refine ⟨he,fun T _ => ⟨ambientPath_cont (hc.mono Icc_subset_Ici_self),?_⟩⟩
    intro t ht
    rcases ht.1.eq_or_lt with h₀|h₀
    · simp [← h₀,freeL,sourceL,ambientPath]
    rw [freeL,ite_eq_right h₀.ne']
    apply Lp.ext
    refine (ref_sub_ae (Y t)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [initialL_ae hε h₀ (Y 0), sourceL_ae hε h₀.le (hc.mono Icc_subset_Ici_self),
      h t h₀] with x hx h₁ h₂
    simp only [Pi.add_apply,hx,h₁.2,h₂.2.2.2]
  rintro ⟨he,h⟩
  have hc : ContinuousOn Y (Ici 0) := by
    intro t ht
    have hl := (h (t+1) (by linarith [show 0 ≤ t from ht])).1 t ⟨ht,by linarith⟩
    apply tendsto_subtype_rng.mpr
    apply hl.mono_of_mem_nhdsWithin (s := Ici 0)
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show t < t+1 by linarith)))
  refine ⟨hc,he,fun t ht => ?_⟩
  have hv := (h t ht.le).law ⟨ht,le_rfl⟩
  have ha := ref_sub_ae (Y t)
  change (Y t).val.fst - refExcess = _ at hv
  rw [hv] at ha
  filter_upwards [ha, Lp.coeFn_add (initialL ε t (Y 0).val) (sourceL ε t (ambientPath Y)),
    initialL_ae hε ht (Y 0), sourceL_ae hε ht.le (hc.mono Icc_subset_Ici_self)]
    with x hx h₀ h₁ h₂
  refine ⟨initialTerm_int hε ht _ x,fun r hr => sourceTerm_int hε (sub_pos.mpr hr.2) _ x,h₂.1,?_⟩
  rw [← hx,h₀,Pi.add_apply,h₁,h₂.2]

theorem Mild.prescribed (hm : Mild ε η q Y) : Prescribed ε (fun s => field (Y s)) Y := by
  rw [← hm.1] at hm
  exact ⟨hm.2.1,fun _ _ => rfl,fun _ ht => (hm.2.2 _ ht).2.2⟩

theorem Plan.Prescribed.segment (h : Prescribed ε E Y) (hε : 0 < ε) (hT : 0 ≤ T) :
    HeatSegment ε (Y 0).val (ambientPath Y) T :=
  ((prescribed_iff_segments hε).mp h).2 _ hT

theorem Plan.Prescribed.restart (h : Prescribed ε E Y) (hε : 0 < ε) (ha : 0 ≤ a) :
    Prescribed ε (fun t => E (a+t)) (fun t => Y (a+t)) := by
  apply (prescribed_iff_segments hε).mpr
  refine ⟨fun _ ht => h.2.1 _ (add_nonneg ha ht),fun T hT => ?_⟩
  rw [add_zero]
  exact (h.segment hε (add_nonneg ha hT)).restart hε ha le_rfl

theorem Plan.Prescribed.unique (hy : Prescribed ε E Y) (hz : Prescribed ε E Z)
    (hε : 0 < ε) (h₀ : Y 0 = Z 0) : EqOn Y Z (Ici 0) := by
  intro t ht
  have hs := hy.segment hε (show 0 ≤ t from ht)
  rw [h₀] at hs
  exact Subtype.ext (hs.unique (hz.segment hε ht) hε
    (fun _ hr => (hy.2.1 _ hr.1).trans (hz.2.1 _ hr.1).symm) (right_mem_Icc.mpr ht))

theorem prescribed_exists (hε : 0 < ε) (hE : ContinuousOn E (Ici 0)) (q : D d)
    (h₀ : field q = E 0) : ∃ Y : ℝ → D d, Prescribed ε E Y ∧ Y 0 = q := by
  obtain ⟨Q,hQ,hf⟩ := prescribed_ambient hε hE q.val
  have hz : Q 0 = q.val := WithLp.ofLp_injective 1 (Prod.ext ((hQ 0 le_rfl).zero le_rfl)
    ((hf 0 le_rfl).trans h₀.symm))
  have hr : ∀ t, 0 ≤ t → ∀ᵐ x : ℝ, raw (Q t) x ∈ Icc (0:ℝ) 1 := by
    intro t ht
    rcases ht.eq_or_lt with ht|ht
    · rw [← ht,hz]
      exact q.property.1
    have h := hQ t ht.le
    filter_upwards [h.profile_version hε ⟨ht,le_rfl⟩] with x hx
    rw [← hx]
    exact h.physical hε ⟨ht,le_rfl⟩ x
  let Y : ℝ → D d := fun t =>
    ⟨Q (max t 0), hr _ (le_max_right _ _),
      ((hQ _ (le_max_right t 0)).mass hε (right_mem_Icc.mpr (le_max_right _ _))).trans
        q.property.2⟩
  have he : EqOn (ambientPath Y) Q (Ici 0) :=
    fun t ht => congrArg Q (max_eq_left ht)
  have hy : Y 0 = q := Subtype.ext ((he (mem_Ici.mpr le_rfl)).trans hz)
  refine ⟨Y,(prescribed_iff_segments hε).mpr ⟨fun t ht => ?_,?_⟩,hy⟩
  · exact (congrArg WithLp.snd (he ht)).trans (hf t ht)
  intro T hT
  rw [hy]
  refine ⟨(hQ T hT).1.congr (he.mono Icc_subset_Ici_self),fun t ht => ?_⟩
  have hs : sourceL ε t (ambientPath Y) = sourceL ε t Q := by
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
      congrArg (heatForcing ε (t-r)) (he hr.1.le)
  rw [he ht.1,hs]
  exact (hQ _ hT).2 t ht

def scalarN (ε : ℝ) (Y : ℝ → D d) : ST := profile ε (Y 0).val (ambientPath Y)

namespace Plan.Prescribed

theorem version (h : Prescribed ε E Y) (hε : 0 < ε) (ht : 0 < t) :
    scalarN ε Y t =ᵐ[volume] density (Y t) :=
  (h.segment hε ht.le).profile_version hε ⟨ht,le_rfl⟩

theorem bounds (h : Prescribed ε E Y) (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    scalarN ε Y t x ∈ Icc (0:ℝ) 1 :=
  (h.segment hε ht.le).physical hε ⟨ht,le_rfl⟩ x

theorem onStrips (h : Prescribed ε E Y) (hε : 0 < ε) :
    OnStrips (scalarN ε Y) := by
  refine ⟨?_,fun a b ha => ⟨1,zero_le_one,fun t ht x => ?_⟩⟩
  · intro p hp
    have h₀ : 0 < p.1 := hp.1
    have h₁ : p.1 < p.1+1 := by linarith
    have hc := (h.segment hε (h₀.trans h₁).le).1
    exact ((profile_cont hε hc (Y 0).val p ⟨⟨h₀,h₁.le⟩,mem_univ _⟩).continuousAt
      (prod_mem_nhds (Ioc_mem_nhds h₀ h₁) univ_mem)).continuousWithinAt
  have hx := h.bounds hε (ha.trans_le ht.1) x
  exact (abs_of_nonneg hx.1).le.trans hx.2

theorem coeff_cont (h : Prescribed ε E Y) : ContinuousOn (coeff Y) (Ioi 0) :=
  continuousOn_const.mul ((continuous_field d).comp_continuousOn (h.1.mono Ioi_subset_Ici_self))

theorem restarts (h : Prescribed ε E Y) (hε : 0 < ε) :
    Restarts ε (scalarN ε Y) (flux (coeff Y) (scalarN ε Y)) := by
  intro s t hs ht x
  have H := h.segment hε (add_pos hs ht).le
  refine (H.profile_restart hε hs ht le_rfl x).trans
    (congrArg (sweep (kernel ε t) (scalarN ε Y s) x + ·) ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' : s+r ∈ Ioc 0 (s+t) := ⟨add_pos hs hr.1, add_le_add_right hr.2.le _⟩
  have hf : (advect (ambientPath Y (s+r)) : ℝ → ℝ) =ᵐ[volume]
      flux (coeff Y) (scalarN ε Y) (s+r) := by
    filter_upwards [H.profile_flux hε hr'] with y hy
    rw [hy, mobility_eq (H.physical hε hr' y)]
    rfl
  exact congrFun (sweep_congr (EventuallyEq.refl _ _) hf) x

theorem regular (h : Prescribed ε E Y) (hε : 0 < ε) : SpatialRegular (scalarN ε Y) :=
  (h.restarts hε).spatialRegular hε h.coeff_cont (h.onStrips hε)

theorem hasProfile (h : Prescribed ε E Y) (hε : 0 < ε) :
    HasProfile ε Y (scalarN ε Y) := by
  have hu := h.regular hε
  exact ⟨h.1,hu.zero,fun _ ht => h.version hε ht,fun _ ht => h.bounds hε ht,hu.dx,hu.dxx,
    hu.one.cont,hu.pdeRate_cont ε h.coeff_cont,
    fun _ ht => (h.restarts hε).classical hε h.coeff_cont hu ht⟩

end Plan.Prescribed
end PeriodicFronts
