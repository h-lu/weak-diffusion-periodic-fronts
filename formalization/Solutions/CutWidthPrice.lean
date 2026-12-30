module
public import Solutions.CutSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior cost at the actual pressure, up to the open endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def outerWidth (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  (TrialFlow.trial d f w).W y (press f w y)

def envelope (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  let u := outerWidth d f w y
  (|u - widthEnd d f w (press f w y)| + (1-y)^2/u) / 2

def expense (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  envelope d f w y ^ 2 / (rim d f w y * B y)

def tailNorm (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  √(∫ y in Ico (f.z sLow) 1, expense d f w y)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem width_mem (hy : y ∈ Ico (f.z sLow) 1) :
    0 < outerWidth d f w y ∧ 1-y ≤ outerWidth d f w y ∧ outerWidth d f w y ≤ capLength d :=
  W_bounds hn hf hw (press_pos hf hw (outer_mem hf hy)) (Ico_subset_Icc_self hy)

theorem envelope_nonneg (hy : y ∈ Ico (f.z sLow) 1) : 0 ≤ envelope d f w y := by
  exact (change_nonneg hn hf hw (press_pos hf hw (outer_mem hf hy)) (Ico_subset_Icc_self hy)).trans
    (change_cost hn hf hw (press_pos hf hw (outer_mem hf hy)) (Ico_subset_Icc_self hy))

theorem envelope_cont : ContinuousOn (envelope d f w) (Ico (f.z sLow) 1) := by
  have hc := (press_cont hf hw).mono (fun _ hx => outer_mem hf hx)
  have hp : ∀ y ∈ Ico (f.z sLow) 1, 0 < press f w y :=
    fun _ hx => press_pos hf hw (outer_mem hf hx)
  have hu := W_cont hn hf hw continuousOn_id hc (fun _ hy => Ico_subset_Icc_self hy) hp
  have hl := W_cont hn hf hw continuousOn_const hc
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le) hp
  exact (((hu.sub hl).abs).add (((continuousOn_const.sub continuousOn_id).pow 2).div
    hu (fun _ hy => (width_mem hn hf hw hy).1.ne'))).div_const _

theorem width_decay :
    ∃ C, 0 < C ∧ ∀ y ∈ Ico (f.z sLow) 1, envelope d f w y ≤ C*(1-y) := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  have hd : 0 < driftBound f w a b :=
    div_pos (mul_pos two_pos (one_div_pos.mpr ha)) (inv_one hf hw hb)
  refine ⟨(driftBound f w a b + 1)/2,by positivity,fun y hy => ?_⟩
  have he := width_change hn hf hw ha (fun _ hx => (h _ hx).1) (h _ (outer_mem hf hy))
    (Ico_subset_Icc_self hy)
  have hu := width_mem hn hf hw hy
  have hh : (1-y)^2 / outerWidth d f w y ≤ 1-y := by
    rw [div_le_iff₀ hu.1,sq]
    exact mul_le_mul_of_nonneg_left hu.2.1 (sub_nonneg.mpr hy.2.le)
  unfold envelope
  dsimp only
  rw [abs_sub_comm]
  change |widthEnd d f w (press f w y) - outerWidth d f w y| ≤ _ at he
  linarith only [hh,he]

end CutCost

end PeriodicFronts
