module
public import Solutions.ShiftedBounds
import Mathlib.Tactic.Linarith

/-!
# Tightness of the whole-line excess without a moment condition
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t M δ : ℝ} {Y : ℝ → D d} {E : ℝ → ℝ} {g : ℝ → ℝ}

def farMass (q : D d) (R : ℝ) := ∫ z in (Icc (-R) R)ᶜ, |density q z - step z|

def TightD (s : Set (D d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ q ∈ s, farMass q R ≤ δ

theorem TightD.mono {s t : Set (D d)} (h : TightD s) (ht : t ⊆ s) : TightD t := by
  intro δ hδ
  obtain ⟨R,hR,hr⟩ := h _ hδ
  exact ⟨R,hR,fun _ hq => hr _ (ht hq)⟩

theorem far_integral_zero (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ z in (Icc (-R) R)ᶜ, g z) atTop (𝓝 0) := by
  have he : (⋂ R : ℝ, (Icc (-R) R)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact (mem_iInter.mp hz |z|) (abs_le.mp le_rfl)
  have hs : Antitone (fun R : ℝ => (Icc (-R) R)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h)
  simpa only [he,setIntegral_empty] using tendsto_setIntegral_of_antitone
    (fun _ => measurableSet_Icc.compl) hs ⟨0,hg.integrableOn⟩

private theorem trapped_far {e f : ℝ} (p : D d) (q : D e) (w : D f) (R : ℝ) {h : ℝ → ℝ}
    (hg : Integrable g) (hh : Integrable h)
    (hq : ∀ᵐ z, |density q z-step z| ≤ g z) (hw : ∀ᵐ z, |density w z-step z| ≤ h z) :
    farMass p R ≤ (∫ z in (Icc (-R) R)ᶜ, g z+h z) + (positiveMass p q + positiveMass w p) := by
  have hi : Integrable (fun z => g z + h z) := hg.add hh
  have hj : Integrable (fun z => surplus p q z + surplus w p z) :=
    (surplus_integrable p q).add (surplus_integrable w p)
  have hsub := setIntegral_le_integral (s := (Icc (-R) R)ᶜ) hj
    (Eventually.of_forall fun z => add_nonneg (surplus_nonneg p q z) (surplus_nonneg w p z))
  rw [integral_add (surplus_integrable p q) (surplus_integrable w p)] at hsub
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [← integral_add hi.integrableOn hj.integrableOn]
  refine setIntegral_mono_ae (excess_integrable p).abs.integrableOn (hi.add hj).integrableOn ?_
  filter_upwards [hq,hw] with z hz hz'
  have hl := (le_abs_self _).trans hz
  have hr := (neg_le_abs _).trans hz'
  have h₁ : density p z - density q z ≤ surplus p q z := le_max_left _ _
  have h₂ : density w z - density p z ≤ surplus w p z := le_max_left _ _
  change |density p z-step z| ≤ g z+h z+(surplus p q z + surplus w p z)
  rw [abs_le]
  constructor
  · linarith only [hr,h₂,surplus_nonneg p q z,(abs_nonneg _).trans hz]
  linarith only [hl,h₁,surplus_nonneg w p z,(abs_nonneg _).trans hz']

theorem Plan.Prescribed.comparator (h : Prescribed ε E Y) (hε : 0 < ε)
    (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M)
    (s : ℝ) : ∃ Z : ℝ → D s, Prescribed ε E Z ∧ Z 0 = compDatum s (E 0) ∧
      ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t, 0 < t → ∀ᵐ z, |density (Z t) z-step z| ≤ g z := by
  obtain ⟨Z,hz,h₀⟩ := prescribed_exists hε h.field_cont (compDatum s (E 0)) (compDatum_field _ _)
  obtain ⟨L,hL,hl⟩ := h.transfer_bound hz hε hM hb
  exact ⟨Z,hz,h₀,hz.exp_majorant hε (by rw [h₀]; exact compDatum_density _ _) hL hl⟩

theorem Plan.Prescribed.tight (h : Prescribed ε E Y) (hε : 0 < ε)
    (hM : 0 < M) (hb : ∀ t ∈ Ici (0:ℝ), |field (Y t)| ≤ M ∧ observe (Y t) ≤ M) :
    TightD (Y '' Ioi 0) := by
  intro δ hδ
  obtain ⟨s,hs⟩ := ((shiftError_tendsto (Y 0)).eventually_lt_const (half_pos hδ)).exists
  obtain ⟨Z,hZ,hz,g,hg,hg'⟩ := h.comparator hε hM hb (-s)
  obtain ⟨W,hW,hw,f,hf,hf'⟩ := h.comparator hε hM hb s
  obtain ⟨R,hR,hr⟩ := (Eventually.and (eventually_gt_atTop (0:ℝ))
    ((far_integral_zero (hg.add hf)).eventually_lt_const (half_pos hδ))).exists
  refine ⟨R,hR,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' : 0 < t := ht
  have hi := add_le_add (h.positiveMass_le hZ hε ht'.le) (hW.positiveMass_le h hε ht'.le)
  rw [hz,hw,compDatum_error] at hi
  exact (trapped_far _ _ _ R hg hf (hg' _ ht) (hf' _ ht)).trans
    ((add_le_add hr.le (hi.trans hs.le)).trans (add_halves δ).le)

theorem evolveD_tight (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    TightD (evolveD hε hη q '' Ioi 0) := by
  obtain ⟨M,hM,hm⟩ := evolveD_bounded hε hη q
  exact (evolveD_mild hε hη q).prescribed.tight hε hM hm

end PeriodicFronts
