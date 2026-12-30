module
public import Solutions.ForwardLegs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two first hits from the left section and their uniform time bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r a b c u j L : ℝ} {P : ℝ → D d} {E s : ℝ → ℝ}

theorem GateRun.earlier (h : GateRun E s j L a b r) (hu : u ≤ a) (hj : 0 < j)
    (he : ∀ t ∈ Ico u a, E t < 0) : GateRun E s j L u b r := by
  obtain ⟨v,hv,hz,hd,hl,hr⟩ := h.zero
  refine ⟨hu.trans_lt h.later,h.endpoint,h.transverse,?_,h.close,
    v,⟨hu.trans_lt hv.1,hv.2⟩,hz,hd,?_,hr⟩
  · intro t ht
    rcases lt_or_ge t a with ha|ha
    · exact (he _ ⟨ht.1,ha⟩).trans hj
    exact h.first _ ⟨ha,ht.2⟩
  intro t ht
  rcases lt_or_ge t a with ha|ha
  · exact he _ ⟨ht.1,ha⟩
  exact hl _ ⟨ha,ht.2⟩

structure SectionTrip (P : ℝ → D d) (r b c : ℝ) : Prop where
  right : GateRun (field ∘ P) (observe ∘ P) jPlus sLow 0 b r
  left : GateRun (-(field ∘ P)) (-(observe ∘ P)) (-jMinus) (-sHigh) b c r

def tripBound (d C r : ℝ) := 2 * (launchTime d C r + 1)

namespace Outgoing

theorem right_hit (h : Outgoing ε η C r P) :
    ∃ b, GateRun (field ∘ P) (observe ∘ P) jPlus sLow 0 b r ∧ b ≤ launchTime d C r + 1 := by
  have hp := h.parameters
  have he : (field ∘ P) 0 < eL := h.electric.trans_lt field_numbers.2.1
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h.field_cont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_lt_const he)
  let u := a/2
  have hu : 0 < u := half_pos ha
  have h₁ (z : ℝ) (hz : z ∈ Icc 0 u) : (field ∘ P) z < eL := by
    rcases hz.1.eq_or_lt with h'|h'
    · rwa [← h']
    exact ha' ⟨h',hz.2.trans_lt (half_lt_self ha)⟩
  obtain ⟨t,ht,hh⟩ := h.left_time le_rfl
  have h₂ : u ≤ t := le_of_not_gt fun ht' => by
    have hh' : field (P t) < eL := h₁ _ ⟨ht.1,ht'.le⟩
    linarith only [hh',hh,el_bound.2]
  obtain ⟨b,hb,hb'⟩ := (h.leg_left hu).gate_run hp.size hp.box hp.size.left le_rfl
    (h₁ _ (right_mem_Icc.mpr hu.le)) h₂ hh.le (fun z hz => h.sensor_lower (hu.le.trans hz))
  exact ⟨b,hb.earlier hu.le hp.size.left.arrival.1 (fun _ hz =>
    (h₁ _ (Ico_subset_Icc_self hz)).trans outer_signs.1),by linarith only [hb',ht.2]⟩

theorem trip (h : Outgoing ε η C r P) :
    ∃ b c, SectionTrip P r b c ∧ c ≤ tripBound d C r := by
  have hp := h.parameters
  obtain ⟨b,hb,hb'⟩ := h.right_hit
  obtain ⟨t,ht,hh⟩ := h.right_time hb.later.le
  have he : eR < (field ∘ P) b := field_numbers.2.2.2.2.1.trans_eq hb.endpoint.symm
  have hl : reverseR (-eR) = -sHigh := by rw [reverseR,neg_neg]; rfl
  have hs : observe (P b) ≤ sHigh := by
    change (observe ∘ P) b ≤ sHigh
    linarith only [(abs_le.mp hb.close).2,hp.size.small,band_width]
  obtain ⟨c,hc,hc'⟩ := (h.leg_right hb.later).gate_run hp.size hp.box hp.size.right le_rfl
    (neg_lt_neg he) ht.1 (neg_le_neg hh.le) (fun z hz => by
      rw [hl,Pi.neg_apply,Function.comp_apply]
      linarith only [h.upper_after hb.later.le hs hz])
  rw [hl] at hc
  exact ⟨b,c,⟨hb,hc⟩,by unfold tripBound; linarith only [hb',hc',ht.2]⟩

theorem min_duration (h : Outgoing ε η C r P) (hc : SectionTrip P r b c) :
    1/40 ≤ b ∧ 1/40 ≤ c-b := by
  have hl := h.parameters
  have hs : |observe (P b)-sLow| ≤ 20*r := hc.right.close
  have ht : |observe (P c)-sHigh| ≤ 20*r := by
    simpa only [Pi.neg_apply,Function.comp_apply,neg_sub_neg,abs_sub_comm sHigh] using hc.left.close
  constructor
  · have hh := (abs_le.mp (h.modulus le_rfl hc.right.later.le)).1
    linarith only [hh,h.sensor.1,(abs_le.mp hs).2,hl.box.visc,hl.size.small,band_width]
  have hh := (abs_le.mp (h.modulus hc.right.later.le hc.left.later.le)).2
  linarith only [hh,(abs_le.mp hs).2,(abs_le.mp ht).1,hl.box.visc,hl.size.small,band_width]

end Outgoing

theorem SectionTrip.end_eq (h : SectionTrip P r b c) : field (P c) = jMinus :=
  neg_injective h.left.endpoint

theorem SectionTrip.end_close (h : SectionTrip P r b c) :
    observe (P c) ∈ Icc (sHigh-20*r) (sHigh+20*r) := by
  have hh : |observe (P c)-sHigh| ≤ 20*r := by
    simpa only [Pi.neg_apply,Function.comp_apply,neg_sub_neg,abs_sub_comm sHigh] using h.left.close
  exact ⟨by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩

theorem SectionTrip.pos (h : SectionTrip P r b c) : 0 < c := h.right.later.trans h.left.later

end PeriodicFronts

