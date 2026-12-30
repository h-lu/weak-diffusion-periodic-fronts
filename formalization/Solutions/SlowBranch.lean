module
public import Solutions.GateRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Field tracking a positive time away from the two endpoints of a leg
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b l j k r : ℝ} {G E s : ℝ → ℝ}

theorem LegLaws.before_fold (h : LegLaws ε η a G E s) (hf : FastBox ε η r)
    (hd : Door G l j r) (hk : 0 < k)
    (ha : E a < l) (hb : E b = j) (hj : ∀ u ∈ Ioo a b, E u < j)
    (hs : ∀ u, G l-k*r ≤ s u)
    (hv : ∀ u, E u ≤ -(1/10) → ∃ v, HasDerivAt s v u ∧ v ≤ -k)
    (ht : a ≤ t) (ht' : t+2*r ≤ b) : E t < l := by
  by_contra! he
  have hr := hf.pos
  have hab : a ≤ b := by linarith
  obtain ⟨c,hc,ec,h₁,_⟩ := h.first_gate le_rfl hab (ha.trans hd.fold)
    (show -(1/10) ≤ E b by rw [hb]; linarith [hd.arrival.1])
  obtain ⟨u,hu,_,h₂,hu'⟩ := h.first_gate le_rfl hc.1.le ha (hd.fold.le.trans_eq ec.symm)
  have hut : u ≤ t := le_of_not_gt fun hlt => he.not_gt (h₂ t ⟨ht,hlt⟩)
  have ho : s c-s u ≤ -k*(c-u) := by
    rcases hu.2.eq_or_lt with e|e
    · rw [e,sub_self,sub_self,mul_zero]
    apply rate_upper e (h.sensor.mono (fun _ hx => hu.1.le.trans hx.1))
    exact fun x hx => hv _ (h₁ _ ⟨hu.1.le.trans hx.1.le,hx.2⟩).le
  have hcu : c-u ≤ r := le_of_mul_le_mul_left (by linarith only [ho,hs c,hu']) hk
  have hsc : s c ≤ G l := (sub_nonpos.mp
    (ho.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hu.2)))).trans hu'
  obtain ⟨v,hv',ev,_⟩ := h.fast_hit hf hc.1.le
    (show E c < j by linarith [hd.arrival.1]) (by linarith [hd.arrival.2]) (fun z hz =>
      (show s c+2*r ≤ G l+5*r by linarith).trans (hd.gap _ ⟨ec.ge.trans hz.1,hz.2⟩))
  exact (hj v ⟨hc.1.trans hv'.1,by linarith [hv'.2]⟩).ne ev

theorem LegLaws.track_branch (h : LegLaws ε η a G E s) (hf : FastBox ε η r)
    (hg : AntitoneOn G (Iic l)) (ha : a ≤ t-r/30)
    (hb : ∀ u ∈ Icc (t-r/30) t, E u ≤ l) (he : ∀ u, E u ∈ Icc (-2) 2) :
    |G (E t)-s t| ≤ 2*r := by
  have hr := hf.pos
  have ht : t-r/30 < t := by linarith
  have hh (u : ℝ) (hu : u ∈ Icc (t-r/30) t) : |s t-s u| ≤ r :=
    h.short_change hf (ha.trans hu.1) ⟨hu.2,by linarith [hu.1]⟩
  have hl := hb _ (right_mem_Icc.mpr ht.le)
  have hη := h.relax
  have hp : 0 < r/(5*η) := by positivity
  have hl' : 4 < r/(5*η)*(t-(t-r/30)) := by
    field_simp
    linarith only [hf.relax]
  rw [abs_le]
  constructor
  · by_contra! hu
    have hv (u : ℝ) (hx : u ∈ Icc (t-r/30) t) (hc : E t ≤ E u) :
        beta*(G (E u)-s u)/η ≤ -(r/(5*η)) := by
      unfold beta
      field_simp
      linarith only [hu,hg hl (hb u hx) hc,(abs_le.mp (hh _ hx)).2]
    have hw : E t-E (t-r/30) ≤ -(r/(5*η))*(t-(t-r/30)) := by
      apply rate_upper ht (h.cont ha _)
      intro u hx
      refine ⟨_,h.field u (ha.trans hx.1.le),hv u (Ioo_subset_Icc_self hx) ?_⟩
      by_contra! hh'
      refine (lt_irrefl (E t)) (below_barrier (h.cont (ha.trans hx.1.le) t) hx.2 hh'.le ?_)
      intro v h₁ h₂
      exact ⟨_,h.field _ (ha.trans (hx.1.le.trans h₁.1)),(hv v
        ⟨hx.1.le.trans h₁.1,h₁.2⟩ h₂.ge).trans_lt (neg_neg_of_pos hp)⟩
    linarith only [hw,hl',(he t).1,(he (t-r/30)).2]
  by_contra! hu
  have hv (u : ℝ) (hx : u ∈ Icc (t-r/30) t) (hc : E u ≤ E t) :
      r/(5*η) ≤ beta*(G (E u)-s u)/η := by
    unfold beta
    field_simp
    linarith only [hu,hg (hb u hx) hl hc,(abs_le.mp (hh _ hx)).1]
  have hw : r/(5*η)*(t-(t-r/30)) ≤ E t-E (t-r/30) := by
    apply rate_lower ht (h.cont ha _)
    intro u hx
    refine ⟨_,h.field u (ha.trans hx.1.le),hv u (Ioo_subset_Icc_self hx) ?_⟩
    by_contra! hh'
    refine (lt_irrefl (E t)) (above_barrier (h.cont (ha.trans hx.1.le) t) hx.2 hh'.le ?_)
    intro v h₁ h₂
    exact ⟨_,h.field _ (ha.trans (hx.1.le.trans h₁.1)),hp.trans_le (hv v
      ⟨hx.1.le.trans h₁.1,h₁.2⟩ h₂.le)⟩
  linarith only [hw,hl',(he t).2,(he (t-r/30)).1]

end PeriodicFronts
