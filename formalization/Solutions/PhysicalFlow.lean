module
public import Solutions.RangeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The physical mild evolution for arbitrary data

The maximum principle below works directly with time increments of the mild
solution. It does not assume classical regularity and so also justifies the
polynomial flux needed for subsequent regularization.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology
set_option autoImplicit false
variable {ε η s t T d : ℝ} {Q : ℝ → Ambient} {q : D d}

/-- The non-strict maximum principle. A positive space-time maximum of the
violation minus c·t is impossible. At that point the heat part is at most
the previous bound, while the drift costs less than c·h as h decreases. -/
theorem HeatSegment.physical (h : HeatSegment ε q.val Q T)
    (hε : 0 < ε) (ht : t ∈ Ioc 0 T) (x : ℝ) :
    profile ε q.val Q t x ∈ Icc (0 : ℝ) 1 := by
  rw [← violation_range]
  by_contra! hbad
  let n := profile ε q.val Q
  let δ := violation (n t x) / 2
  have hδ : 0 < δ := half_pos hbad
  let c := δ / t
  have ht₀ := ht.1
  have hc : 0 < c := div_pos hδ ht₀
  let S := (Ioc 0 T ×ˢ (univ : Set ℝ))
  let w := fun p : ℝ × ℝ => violation (n p.1 p.2) - c*p.1
  have hw : w (t,x) = δ := by
    change violation (n t x) - δ / t * t = δ
    rw [div_mul_cancel₀ _ ht₀.ne']
    unfold δ
    ring
  obtain ⟨K,hK,hsub,hmem⟩ := h.violation_compact hε (ht₀.trans_le ht.2) hδ
  have h₀ : (t,x) ∈ K := hmem t ht x (half_le_self hbad.le)
  have hwc : ContinuousOn w S :=
    (continuous_violation.comp_continuousOn (profile_cont hε h.1 q.val)).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  obtain ⟨⟨u,y⟩,hu,hm⟩ := hK.exists_isMaxOn ⟨_,h₀⟩ (hwc.mono hsub)
  have hu' : u ∈ Ioc 0 T := (hsub hu).1
  have hu₀ : 0 < u := hu'.1
  have hwm : δ ≤ w (u,y) := hw.ge.trans (hm h₀)
  have hw' : ∀ r ∈ Ioc 0 T, ∀ z, violation (n r z) ≤ w (u,y) + c*r := by
    intro r hr z
    by_cases hv : δ ≤ violation (n r z)
    · rw [← sub_le_iff_le_add]
      change w (r,z) ≤ w (u,y)
      exact hm (a := (r,z)) (hmem r hr z hv)
    exact (lt_of_not_ge hv).le.trans
      (hwm.trans (le_add_of_nonneg_right (mul_pos hc hr.1).le))
  have hv : profile ε q.val Q u y ∉ Icc (0 : ℝ) 1 := by
    rw [← violation_range]
    change δ ≤ violation (n u y) - c*u at hwm
    change ¬ violation (n u y) ≤ 0
    linarith [mul_pos hc hu₀]
  obtain ⟨a,ha,hd⟩ := (Eventually.and (Ioo_mem_nhdsGT hu₀ : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 u)
    (h.drift_small hε hu' hv (half_pos hc))).exists
  have hs : u-a ∈ Ioc 0 T := ⟨sub_pos.mpr ha.2, (sub_le_self _ ha.1.le).trans hu'.2⟩
  have he := h.profile_restart hε hs.1 ha.1 (by rw [sub_add_cancel]; exact hu'.2) y
  rw [sub_add_cancel] at he
  have hh := violation_heat hε ha.1 (profile_cont_x hε h.1 hs q.val).aestronglyMeasurable
    (Eventually.of_forall (hw' _ hs)) y
  have hk := (violation_add _ _).trans (add_le_add hh hd)
  rw [← he] at hk
  change violation (n u y) ≤ violation (n u y) - c*u + c*(u-a) + a*(c/2) at hk
  linarith [mul_pos hc ha.1]

theorem OnSegment.physical (h : OnSegment ε η q.val Q T)
    (hε : 0 < ε) (_hη : 0 < η) (ht : t ∈ Ioc 0 T) (x : ℝ) :
    profile ε q.val Q t x ∈ Icc (0 : ℝ) 1 :=
  h.heat.physical hε ht x

theorem ambientFlow_physical (hε : 0 < ε) (hη : 0 < η) (q : D d) (t : ℝ) :
    ∀ᵐ x : ℝ, raw (ambientFlow hε hη q.val t) x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt t 0 with ht|ht
  · rw [ambientFlow_neg hε hη q.val ht]
    exact q.property.1
  have h := ambientFlow_segment hε hη q.val ht.le
  have ht' : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  filter_upwards [h.profile_version hε ht'] with x hx
  rw [← hx]
  exact h.physical hε hη ht' x

/-- Actual trajectories in the physical mass slice. -/
def evolveD (hε : 0 < ε) (hη : 0 < η) (q : D d) (t : ℝ) : D d :=
  ⟨ambientFlow hε hη q.val t, ambientFlow_physical hε hη q t,
    (ambientFlow_mass hε hη q.val t).trans q.property.2⟩

theorem evolveD_mild (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    Mild ε η q (evolveD hε hη q) :=
  (mild_iff_segments hε hη _ _).mpr fun _ hT => ambientFlow_segment hε hη q.val hT

theorem mild_global (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ∃ Y : ℝ → D d, Mild ε η q Y ∧
      ∀ Z : ℝ → D d, Mild ε η q Z → EqOn Z Y (Ici 0) :=
  ⟨_, evolveD_mild hε hη q, fun _ h => mild_unique hε hη h (evolveD_mild hε hη q)⟩

@[simp] theorem evolveD_zero (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    evolveD hε hη q 0 = q := (evolveD_mild hε hη q).1

theorem evolveD_add (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    evolveD hε hη q (s+t) = evolveD hε hη (evolveD hε hη q s) t :=
  Subtype.ext (ambientFlow_add hε hη _ hs ht)

theorem evolveD_cont_data (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t) :
    Continuous (fun q : D d => evolveD hε hη q t) :=
  ((ambientFlow_cont_data hε hη ht).comp continuous_subtype_val).subtype_mk _


theorem evolveD_field_deriv (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    HasDerivAt (fun s => field (evolveD hε hη q s)) (feedback (evolveD hε hη q t) / η) t := by
  rw [← drive_physical]
  have hu : t < t+1 := by linarith
  exact ((ambientFlow_segment hε hη q.val (ht.trans hu).le).field_deriv (ht.trans hu).le
    ⟨ht.le, hu.le⟩).hasDerivAt (Icc_mem_nhds ht hu)

theorem evolveD_field_contDiff (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ContinuousOn (deriv (fun s => field (evolveD hε hη q s))) (Ioi 0) := by
  have hc := (continuous_feedback d).comp_continuousOn (evolveD_mild hε hη q).2.1
  exact ((hc.mono Ioi_subset_Ici_self).div_const η).congr
    (fun _ hs => (evolveD_field_deriv hε hη q hs).deriv)

def evolveN (hε : 0 < ε) (hη : 0 < η) (q : D d) :=
  profile ε q.val (ambientFlow hε hη q.val)

theorem evolveN_ae (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    evolveN hε hη q t =ᵐ[volume] density (evolveD hε hη q t) :=
  (ambientFlow_segment hε hη q.val ht.le).profile_version hε ⟨ht,le_rfl⟩

theorem evolveN_range (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) (x : ℝ) :
    evolveN hε hη q t x ∈ Icc (0 : ℝ) 1 :=
  (ambientFlow_segment hε hη q.val ht.le).physical hε hη ⟨ht,le_rfl⟩ x

theorem evolveN_cont (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ContinuousOn (Function.uncurry (evolveN hε hη q)) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have h₀ : 0 < p.1 := hp.1
  have h₁ : p.1 < p.1+1 := by linarith
  have hc := (ambientFlow_segment hε hη q.val (h₀.trans h₁).le).1
  exact ((profile_cont hε hc q.val p ⟨⟨h₀,h₁.le⟩,mem_univ _⟩).continuousAt
    (prod_mem_nhds (Ioc_mem_nhds h₀ h₁) univ_mem)).continuousWithinAt

theorem evolveN_restart (hε : 0 < ε) (hη : 0 < η) (q : D d) (hs : 0 ≤ s) (ht : 0 < t) :
    evolveN hε hη q (s+t) = evolveN hε hη (evolveD hε hη q s) t := by
  have he := evolveN_ae hε hη q (add_pos_of_nonneg_of_pos hs ht)
  rw [evolveD_add hε hη _ hs ht.le] at he
  exact Measure.eq_of_ae_eq (he.trans (evolveN_ae hε hη _ ht).symm)
    (profile_cont_x hε (ambientFlow_segment hε hη _ (add_nonneg hs ht.le)).1
      ⟨add_pos_of_nonneg_of_pos hs ht,le_rfl⟩ _)
    (profile_cont_x hε (ambientFlow_segment hε hη _ ht.le).1 ⟨ht,le_rfl⟩ _)

end PeriodicFronts
