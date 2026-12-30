module
public import Solutions.CenterSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rebasing the first response integral at the actual low pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def base (f : Shape) (w : ℝ → ℝ) := press f w (f.z sLow)

def direct (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  slice d f w (base f w) (press f w x) x

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem base_pos : 0 < base f w := press_pos hf hw (hf.level low_band)

theorem variable_int {P : ℝ → ℝ} (ha : 0 < a) (hc : ContinuousOn P levels)
    (hp : ∀ x ∈ levels, 0 < P x) :
    IntegrableOn (fun x => slice d f w a (P x) x) (Ico 0 (f.z sLow)) := by
  have hh : ContinuousOn (fun x => slice d f w a (P x) x) levels :=
    moving_integral_cont (F := fun x p => (TrialFlow.trial d f w).response p x) ha
      (response_actual hf hw continuous_snd.continuousOn continuous_fst.continuousOn
        (fun _ h => h.2) (fun _ h => h.1)) hc hp
  exact ((hh.mono (short_closed (hf.level low_band))).integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem direct_int : IntegrableOn (direct d f w) (Ico 0 (f.z sLow)) :=
  variable_int hf hw (base_pos hf hw) (press_cont hf hw) (fun _ hx => press_pos hf hw hx)

theorem direct_secant (hx : x ∈ levels) :
    ∃ p ∈ uIcc (base f w) (press f w x), 0 < p ∧
      direct d f w x = dev f w x * (TrialFlow.trial d f w).response p x := by
  have hc : ContinuousOn (fun p => (TrialFlow.trial d f w).response p x) (Ioi 0) :=
    response_actual hf hw continuousOn_id continuousOn_const (fun _ ht => ht) (fun _ _ => hx)
  have ha := base_pos hf hw
  have hb := press_pos hf hw hx
  obtain ⟨p,hp,he⟩ := TraceCost.pressure_mean hc ha hb
  exact ⟨p,hp,pos_interval ha hb hp,he⟩

theorem first_split (hn : Near d) :
    (TrialFlow.trial d f w).first =
      (∫ x in Ico 0 (f.z sLow), direct d f w x) +
      (∫ p in project d f w..base f w, (TrialFlow.trial d f w).primitive p (f.z sLow)) := by
  have hp : 0 < project d f w := project_pos hf hw
  have hb := base_pos hf hw
  have hi := variable_int (P := fun _ => base f w) hf hw hp continuousOn_const (fun _ _ => hb)
  rw [← slice_swap hn hf hw hp hb,add_comm,← integral_add hi (direct_int hf hw)]
  refine setIntegral_congr_fun measurableSet_Ico (fun x hx => ?_)
  have hy := short (hf.level low_band) hx
  exact (intervalIntegral.integral_add_adjacent_intervals (TrialFlow.response_int hf hw hy hp hb)
    (TrialFlow.response_int hf hw hy hb (press_pos hf hw hy))).symm

end CenterLaw

end PeriodicFronts
