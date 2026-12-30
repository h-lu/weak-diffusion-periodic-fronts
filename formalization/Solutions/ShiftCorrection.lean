module
public import Solutions.ShiftFading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The extra mass term has integrable product with the actual pressure gradient
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

theorem portion_bound (hH : 0 < H) (hl : H ≤ l) (hr : H ≤ r) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    |m/(2*l) - (m-t)/(2*r)| ≤ m/2 * (|l-r|/H^2) + t/(2*H) := by
  have h₁ := hH.trans_le hl
  have h₂ := hH.trans_le hr
  have hi : H^2 ≤ l*r := by rw [sq]; exact mul_le_mul hl hr hH.le h₁.le
  rw [show m/(2*l) - (m-t)/(2*r) = m/2 * ((r-l)/(l*r)) + t/(2*r) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div (r-l),abs_sub_comm,abs_of_pos (mul_pos h₁ h₂),
    abs_of_nonneg (div_nonneg hm two_pos.le),abs_of_nonneg (div_nonneg ht (by positivity : 0 ≤ 2*r))]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hH) hi) (by positivity))
    (div_le_div_of_nonneg_left ht (by positivity) (mul_le_mul_of_nonneg_left hr two_pos.le))

theorem correction_one (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :
    correction d f w p 1 = gap d/(2*(TrialFlow.trial d f w).W 1 p) := by
  simp [correction,portion,actualMass]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem correction_cont (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun e => correction d f w (P e) (Y e)) S :=
  portion_cont hf hY (W_cont hn hf hw hY hP hy hp) (fun _ he => ext_level hf (hy _ he))
    (fun _ he => (W_bounds hn hf hw (hp _ he) (hy _ he)).1)

theorem corr_diff_cont : ContinuousOn (corrDiff d f w) (Ico (f.z sLow) 1) := by
  have hc := (press_cont hf hw).mono (fun _ hy => outer_mem hf hy)
  have hp : ∀ y ∈ Ico (f.z sLow) 1, 0 < press f w y := fun _ hy => press_pos hf hw (outer_mem hf hy)
  exact (correction_cont hn hf hw hc continuousOn_const hp
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le)).sub
      (correction_cont hn hf hw hc continuousOn_id hp (fun _ hy => Ico_subset_Icc_self hy))

theorem corr_int (hr : Regular f w) :
    IntegrableOn (fun y => corrDiff d f w y * deriv (press f w) y) (Ico (f.z sLow) 1) := by
  obtain ⟨a,b,ha,hb,h⟩ := bracket hf hw
  have ht := hn.1
  have hk := kernelBound_pos hn hf hw ha hb
  have hs := floor_pos hn ha
  have hl : ∀ x ∈ levels, a ≤ press f w x := fun _ hx => (h _ hx).1
  refine flux_integrable (C := gap d/2 * kernelBound d f w a b + (1/a)/floorWidth d a)
    hn hf hr (corr_diff_cont hn hf hw) (by positivity) ?_
  intro y hy
  have hj := Ico_subset_Icc_self hy
  have hm := tail_bound hf hw ha hl (ext_level hf hj)
  have hu := h y (outer_mem hf hy)
  have hv {z : ℝ} (hz : z ∈ Icc (f.z sLow) 1) := width_lower hn hf hw ha hl hu.1 hz
  rw [corrDiff,correction_one,correction,portion]
  refine (portion_bound hs (hv (right_mem_Icc.mpr (hf.level low_band).2.le))
      (hv hj) ht.le hm.1).trans ?_
  have hi := div_le_div_of_nonneg_right (width_change hn hf hw ha hl hu hj) (sq_nonneg (floorWidth d a))
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (div_nonneg ht.le two_pos.le))
    (div_le_div_of_nonneg_right hm.2 (by positivity : 0 ≤ 2*floorWidth d a))).trans ?_
  rw [kernelBound]
  exact le_of_eq (by ring)

end ShiftMode

end PeriodicFronts
