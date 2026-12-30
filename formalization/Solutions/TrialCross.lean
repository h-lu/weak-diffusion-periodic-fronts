module
public import Solutions.TrialLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Solving the trial tail constraint on both sides of the origin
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


def lengthAt (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  Function.invFunOn (mass f w p) (Ioo 0 2)

def cross (f : Shape) (w : ℝ → ℝ) (δ p : ℝ) := 1 - lengthAt f w p δ

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem mass_pos (hp : 0 < p) (hl : l ∈ Ioo (0:ℝ) 2) : 0 < mass f w p l :=
  (mass_zero f w p).symm.trans_lt (mass_inc hf hw hp strip_zero (Ioo_subset_Ico_self hl) hl.1)

theorem shell_anti (hx : x ∈ strip) :
    StrictAntiOn (fun p => shell f w p x) (Ioi (0:ℝ)) := by
  intro p hp q hq h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (inv_anti hf hw (B_closed (strip_reflect hx)) hp hq h) two_pos) (sub_pos.mpr hx.2)

theorem mass_anti (hl : l ∈ Ioo (0:ℝ) 2) :
    StrictAntiOn (fun p => mass f w p l) (Ioi (0:ℝ)) := by
  intro p hp q hq h
  have hi := within_strip (Ioo_subset_Ico_self hl)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl.1
    ((shell_cont hf hw hq).mono hi) ((shell_cont hf hw hp).mono hi)
    (fun _ hx => (shell_anti hf hw (hi (Ioc_subset_Icc_self hx)) hp hq h).le)
    ⟨_,left_mem_Icc.mpr hl.1.le,shell_anti hf hw strip_zero hp hq h⟩

theorem solve_mass (hp : 0 < p) (hq : 0 < q) :
    lengthAt f w p q ∈ Ioo (0:ℝ) 2 ∧ mass f w p (lengthAt f w p q) = q :=
  Function.invFunOn_pos (f := mass f w p) (s := Ioo (0:ℝ) 2) (b := q)
    (mass_covers hf hw hp hq).exists

theorem length_mem (hp : 0 < p) (hq : 0 < q) : lengthAt f w p q ∈ strip :=
  Ioo_subset_Ico_self (solve_mass hf hw hp hq).1

theorem cross_mem (hδ : 0 < δ) (hp : 0 < p) :
    cross f w δ p ∈ openLevels := strip_open (solve_mass hf hw hp hδ).1

theorem cross_mass (hδ : 0 < δ) (hp : 0 < p) :
    mass f w p (1-cross f w δ p) = δ := by
  rw [cross,sub_sub_cancel,(solve_mass hf hw hp hδ).2]

theorem cross_anti (hδ : 0 < δ) : StrictAntiOn (cross f w δ) (Ioi (0:ℝ)) := by
  intro p hp q hq h
  have ha := solve_mass hf hw hp hδ
  have hb := solve_mass hf hw hq hδ
  apply sub_lt_sub_left
  apply ((mass_inc hf hw hq).lt_iff_lt (Ioo_subset_Ico_self ha.1) (Ioo_subset_Ico_self hb.1)).mp
  exact (mass_anti hf hw ha.1 hp hq h).trans_eq (ha.2.trans hb.2.symm)

omit hf hw in
theorem Curve.length_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {P L R : E → ℝ} (h : Curve d w G)
    (hL : ContinuousOn L S) (hP : ContinuousOn P S) (hR : ContinuousOn R S)
    (hp : ∀ e ∈ S, 0 < P e) (hr : ∀ e ∈ S, 0 < R e) :
    ContinuousOn (fun e => lengthAt (G (L e)) w (P e) (R e)) S := by
  exact cont_root (F := fun e => mass (G (L e)) w (P e)) isOpen_Ioo hR
    (fun e he => (mass_inc (h.valid _) h.speed (hp _ he)).mono Ioo_subset_Ico_self)
    (fun l hl => h.mass_cont hL hP continuousOn_const hp (fun _ _ => Ioo_subset_Ico_self hl))
    (fun _ he => solve_mass (h.valid _) h.speed (hp _ he) (hr _ he))

omit hf hw in
theorem Curve.cross_cont {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set E} {P L : E → ℝ} (h : Curve d w G) (hδ : 0 < δ)
    (hL : ContinuousOn L S) (hP : ContinuousOn P S) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => cross (G (L e)) w δ (P e)) S :=
  continuousOn_const.sub (h.length_cont hL hP continuousOn_const hp (fun _ _ => hδ))

theorem cross_cont (hδ : 0 < δ) : ContinuousOn (cross f w δ) (Ioi (0:ℝ)) :=
  (constant_curve hf hw).cross_cont (L := fun _ => 0) (P := id)
    hδ continuousOn_const continuousOn_id (fun _ he => he)

end TrialFlow

end PeriodicFronts
