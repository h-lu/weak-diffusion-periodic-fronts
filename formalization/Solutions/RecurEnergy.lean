module
public import Solutions.RecurCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Passage through the cap and continuity of the moving entropy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℕ → ℝ → Shape}

namespace Converges
variable (h : Converges d k M P G) (hw : Speed w)
include h


include hw

theorem actual_limit (t : ℝ) (hy : y ∈ levels) :
    Tendsto (fun i => actualMass (P i t) (1-y)) atTop (𝓝 (actualMass (G t) (1-y))) := by
  obtain ⟨a,_,ha,_,_,hP⟩ := h.bounds hw t
  have hi : Ico y 1 ⊆ levels := fun _ he => ⟨hy.1.trans he.1,he.2⟩
  simp only [actual_level _ hy]
  refine Tendsto.const_mul _ (average (C := 1/a) measurableSet_Ico measure_Ico_lt_top.ne
    (fun i => (continuousOn_const.sub (continuousOn_id' _)).mul
      ((low_cont (h.reads i t).valid).mono hi)) (fun i x hx => ?_)
    ((ae_restrict_mem measurableSet_Ico).mono fun _ hx => (h.at_low t (hi hx)).const_mul _))
  have hh := low_weight (h.reads i t).valid hw ha (fun _ hu => (hP i _ hu).1) (hi hx)
  exact (abs_of_nonneg hh.1).trans_le hh.2

theorem cap_limit (t : ℝ) (hp : 0 < p) (hy : y ∈ levels)
    (hy' : (G t).z sLow < y) :
    Tendsto (fun i => (TrialFlow.trial d (P i t) w).W y p) atTop (𝓝 ((TrialFlow.trial d (G t) w).W y p)) := by
  simp only [W_eq]
  exact tendsto_const_nhds.min (h.length_limit hw t hp
    (raw_pos_rhs (h.read t).valid hw hp ⟨hy'.le,hy.2⟩)
    ((h.mass_limit hw t (Ioo_subset_Ico_self (strip_of_level hy)) hp).add
      ((h.actual_limit hw t hy).const_sub _)))

theorem factor_limit (hn : Near d) (t : ℝ) (hp : 0 < p) (hy : y ∈ levels)
    (hne : y ≠ (G t).z sLow) :
    Tendsto (fun i => (TrialFlow.trial d (P i t) w).factor y p) atTop (𝓝 ((TrialFlow.trial d (G t) w).factor y p)) := by
  have hu := h.at_level t low_band
  unfold Trial.factor
  change Tendsto (fun i => if y ≤ (P i t).z sLow then (1:ℝ)
    else (1-y)/(TrialFlow.trial d (P i t) w).W y p) atTop
    (𝓝 (if y ≤ (G t).z sLow then (1:ℝ) else (1-y)/(TrialFlow.trial d (G t) w).W y p))
  rcases hne.lt_or_gt with he|he
  · rw [if_pos he.le]
    exact tendsto_const_nhds.congr' ((hu.eventually_const_lt he).mono fun i hh =>
      (if_pos hh.le).symm)
  rw [if_neg (not_le.mpr he)]
  have hz := (W_bounds hn (h.read t).valid hw hp ⟨he.le,hy.2.le⟩).1
  refine (tendsto_const_nhds.div (h.cap_limit hw t hp hy he) hz.ne').congr' ?_
  filter_upwards [hu.eventually_lt_const he] with i hi
  exact (if_neg (not_le.mpr hi)).symm

theorem energy_limit (hn : Near d) (t : ℝ) (hy : y ∈ levels) (hne : y ≠ (G t).z sLow) :
    Tendsto (fun i => (TrialFlow.trial d (P i t) w).energy y) atTop (𝓝 ((TrialFlow.trial d (G t) w).energy y)) := by
  obtain ⟨a,b,ha,hb,hG,hP⟩ := h.bounds hw t
  have hi : Icc a b ⊆ Ioi (0:ℝ) := fun _ he => ha.trans_le he.1
  exact Recur.oriented (F := fun i => integrand d (P i t) w y)
    (H := integrand d (G t) w y)
    (fun i => (integrand_p hn (h.reads i t).valid hw hy).mono hi)
    (fun i _ hp => integrand_bound hn (h.reads i t).valid hw ha
      (fun _ hu => (hP i _ hu).1) hp.1 hy)
    (fun _ hp => (h.factor_limit hw hn t (hi hp) hy hne).mul
      ((h.velocity_limit hw t (levels_open hy) (hi hp)).sub (h.at_low t hy)))
    ((integrand_p hn (h.read t).valid hw hy).mono hi)
    (h.center_limit hw hn t) (center_in hn (h.read t).valid hw ha hb hG).1
    (fun i => (center_in hn (h.reads i t).valid hw ha hb (hP i)).1)
    (h.pressure hw t hy) (hG _ hy) (fun i => hP i _ hy)

theorem entropy (hn : Near d) (t : ℝ) :
    Tendsto (fun i => (TrialFlow.trial d (P i t) w).H) atTop (𝓝 ((TrialFlow.trial d (G t) w).H)) := by
  obtain ⟨a,b,ha,hb,_,hP⟩ := h.bounds hw t
  refine average (C := bound d a * b) measurableSet_Ico measure_Ico_lt_top.ne
    (fun i => energy_cont hn (h.reads i t).valid hw)
    (fun i _ hy => energy_upper hn (h.reads i t).valid hw ha hb (hP i) hy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico,Measure.ae_ne _ ((G t).z sLow)] with y hy he
  exact h.energy_limit hw hn t hy he

end Converges

end Recur

end PeriodicFronts
