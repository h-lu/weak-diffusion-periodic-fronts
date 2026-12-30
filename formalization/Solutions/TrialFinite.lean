module
public import Solutions.TrialOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Every realized near trajectory carries a trial satisfying all frozen finiteness clauses
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem second_int (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    IntervalIntegrable (fun p => (trial d f w).primitive p 1 -
      (trial d f w).primitive p (f.z sLow)) volume (project d f w) (press f w (f.z sLow)) := by
  have hz := hf.level low_band
  exact (((primitive_p hf hw hn (right_mem_Icc.mpr hz.2.le)).sub
    (primitive_p hf hw hn (left_mem_Icc.mpr hz.2.le))).mono
      (pos_interval (project_pos hf hw) (press_pos hf hw hz))).intervalIntegrable

theorem third_int (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    IntervalIntegrable (fun p => (trial d f w).primitive p 1)
      volume (center d f w) (project d f w) :=
  ((primitive_p hf hw hn (right_mem_Icc.mpr (hf.level low_band).2.le)).mono
    (pos_interval (center_pos hn hf hw) (project_pos hf hw))).intervalIntegrable

theorem trial_finite (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    (trial d f w).Finite := by
  refine ⟨energy_int hn hf hw,hr.inside_int hf hw,outside_int hn hf hw hr,
    fun y hy => ⟨hr.diff hy,integrand_int hn hf hw hy (center_pos hn hf hw) (press_pos hf hw hy)⟩,
    edge_int hn hf hw hr,?_,first_int hf hw,second_int hn hf hw,third_int hn hf hw,
    fourth_int hn hf hw hr,fun _ hp _ hy => primitive_input hf hw hp hy,?_⟩
  · intro y hy
    have he := short (hf.level low_band) hy
    exact response_int hf hw he (project_pos hf hw) (press_pos hf hw he)
  exact fun _ hp _ hy => ⟨norm_pos hf hw (levels_open hy) hp,response_input hf hw hp hy⟩

theorem on_limit (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    OnLimit d w G (along d G w) :=
  fun t => ⟨trial_matches hn (ho.1 _) hw,
    trial_finite hn (ho.1 _) hw (occurs_regular ho hn.low hw (rescaled t))⟩

theorem realized_trial (hn : Near d) (hw : Speed w) (ho : Occurs d G) :
    ∃ A, OnLimit d w G A ∧ (∃ L, ∀ t, (A t).H ≤ L) ∧
      ∀ t, 0 ≤ (A t).H ∧ ((A t).H = 0 ↔ ∀ y ∈ levels, (A t).h y = (A t).c) :=
  ⟨_,on_limit hn hw ho,H_uniform hn ho hw,fun _ =>
    ⟨H_nonneg hn (ho.1 _) hw,H_zero hn (ho.1 _) hw⟩⟩

end TrialFlow

end PeriodicFronts
