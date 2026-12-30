module
public import Solutions.TrialCutComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The observed trial width satisfies the constrained maximum condition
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

def optWidth (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  (trial d f w).W (max (f.z sLow) y) p

def optValue (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  cutValue d f w p y (optWidth d f w p y)

def optRate (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  cutRate f w p y (optWidth d f w p y)

theorem opt_outer (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hy : f.z sLow ≤ y) :
    optWidth d f w p y = (trial d f w).W y p := by rw [optWidth,max_eq_right hy]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem opt_inner (hp : 0 < p) (hy : y ≤ f.z sLow) :
    optWidth d f w p y = 1-f.z sLow := by
  rw [optWidth,max_eq_left hy,W_eq,raw_left hf hw hp,min_eq_right (cap_exterior hn hf)]

theorem opt_mem (hp : 0 < p) (hy : y ≤ 1) :
    optWidth d f w p y ∈ Ioc 0 (capLength d) :=
  let h := W_bounds hn hf hw hp (project_level hf hy)
  ⟨h.1,h.2.2⟩

theorem opt_short (hp : 0 < p) (hy : y ≤ 1) :
    optWidth d f w p y ∈ Ioc (0:ℝ) 1 :=
  let h := opt_mem hn hf hw hp hy
  ⟨h.1,h.2.trans (cap_spec hn).1.2.le⟩

theorem opt_mass (hp : 0 < p) (hy : y ≤ 1) :
    mixedMass f w p y (optWidth d f w p y) = gap d ∨
    optWidth d f w p y = capLength d ∧ mixedMass f w p y (optWidth d f w p y) ≤ gap d := by
  rcases le_total y (f.z sLow) with ha|ha
  · left
    rw [opt_inner hn hf hw hp ha,mixedMass,sub_sub_cancel,min_eq_left ha,max_eq_right ha,
      sub_self,zero_add,actual_outside hf]
  have hb : y ∈ Icc (f.z sLow) 1 := ⟨ha,hy⟩
  have hr := raw_closed hn hf hw hp hb
  have he : 1-(trial d f w).W y p ≤ y := sub_le_comm.mp (W_bounds hn hf hw hp hb).2.1
  rw [opt_outer _ _ _ _ ha,mixedMass,min_eq_right he,max_eq_left he,sub_sub_cancel,W_eq]
  rcases le_total (raw d f w y p) (capLength d) with hh|hh
  · left
    rw [min_eq_right hh,hr.2]
    ring
  right
  rw [min_eq_left hh]
  have hc := (cap_spec hn).1
  have hm : capLength d ∈ strip := ⟨hc.1.le,by linarith only [hc.2]⟩
  have hle := (mass_inc hf hw hp).monotoneOn hm (Ioo_subset_Ico_self hr.1) hh
  exact ⟨rfl,by linarith only [hle,hr.2]⟩

theorem cut_maximal (hp : 0 < p) (hy : y ∈ Icc (0:ℝ) 1) (hl : l ∈ Ioc 0 (capLength d)) :
    cutValue d f w p y l ≤ optValue d f w p y := by
  apply (cut_comparison hf hw hp hy hl.1 (opt_short hn hf hw hp hy.2)).trans
  apply add_le_of_nonpos_right
  rcases opt_mass hn hf hw hp hy.2 with he|⟨he,hm⟩
  · rw [he,sub_self,mul_zero,zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (one_div_le_one_div_of_le hl.1 (hl.2.trans_eq he.symm)))
    (sub_nonpos.mpr hm)) two_pos.le

end TrialFlow

end PeriodicFronts
