module
public import Solutions.TrialPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous trial mass integrand for every exterior length below two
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


def strip := Ico (0:ℝ) 2

def shell (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  2 * inverse f w (B (1-x)) p / (2-x)

def mass (f : Shape) (w : ℝ → ℝ) (p l : ℝ) := ∫ x in (0:ℝ)..l, shell f w p x

theorem strip_zero : 0 ∈ strip := ⟨le_rfl,by norm_num⟩
theorem strip_one : 1 ∈ strip := ⟨zero_le_one,by norm_num⟩

theorem within_strip (hl : l ∈ strip) : Icc 0 l ⊆ strip :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt hl.2⟩

theorem strip_reflect (hx : x ∈ strip) : 1-x ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith only [hx.2],sub_le_self _ hx.1⟩

theorem strip_open (hx : x ∈ Ioo (0:ℝ) 2) : 1-x ∈ openLevels :=
  ⟨by linarith only [hx.2],sub_lt_self _ hx.1⟩

theorem strip_B (x : ℝ) : B (1-x) = x*(2-x) := by unfold B; ring

theorem shell_eq (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 2) :
    shell f w p x = 2 * (x * velocity f w (1-x) p) := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  rw [shell,velocity,strip_B]
  field_simp

theorem mass_eq (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hl : l ∈ strip) :
    mass f w p l = 2 * ∫ x in Ioo (0:ℝ) l, x * velocity f w (1-x) p := by
  rw [mass,← integral_const_mul,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hl.1]
  exact intervalIntegral.integral_congr_Ioo_of_le hl.1 fun x hx =>
    shell_eq _ _ _ ⟨hx.1,hx.2.trans hl.2⟩

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

theorem Curve.shell_cont (h : Curve d w G) (hL : ContinuousOn L S)
    (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ strip) :
    ContinuousOn (fun e => shell (G (L e)) w (P e) (Y e)) S :=
  (continuousOn_const.mul (h.inv hL
    (B_cont.comp_continuousOn (continuousOn_const.sub hY)) hP
    (fun _ he => B_closed (strip_reflect (hy _ he))) hp)).div (continuousOn_const.sub hY)
      fun _ he => (sub_pos.mpr (hy _ he).2).ne'

theorem Curve.mass_cont (h : Curve d w G) (hL : ContinuousOn L S)
    (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ strip) :
    ContinuousOn (fun e => mass (G (L e)) w (P e) (Y e)) S := by
  refine param_primitive (F := fun e => shell (G (L e)) w (P e)) (I := strip)
    hY (fun e he => ?_) ?_
  · rw [uIcc_of_le (hy e he).1]
    exact within_strip (hy e he)
  exact h.shell_cont (L := fun z => L z.1) (P := fun z => P z.1) (Y := Prod.snd)
    (hL.comp (s := S ×ˢ strip) continuous_fst.continuousOn (fun _ h => h.1))
    (hP.comp (s := S ×ˢ strip) continuous_fst.continuousOn (fun _ h => h.1))
    continuous_snd.continuousOn (fun _ h => hp _ h.1) (fun _ h => h.2)

variable (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
include hf hw hp

theorem shell_zero : shell f w p 0 = 1/p := by
  simp only [shell,sub_zero,show B 1 = 0 by norm_num [B],inv_zero hf hw hp]
  ring

theorem shell_cont : ContinuousOn (shell f w p) strip :=
  (constant_curve hf hw).shell_cont (L := fun _ => 0) (Y := id) (P := fun _ => p)
    continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hp) (fun _ h => h)

theorem shell_pos (hx : x ∈ strip) : 0 < shell f w p x :=
  div_pos (mul_pos two_pos (solve hf hw (B_closed (strip_reflect hx)) hp).1) (sub_pos.mpr hx.2)

theorem mass_cont : ContinuousOn (mass f w p) strip :=
  (constant_curve hf hw).mass_cont (L := fun _ => 0) (Y := id) (P := fun _ => p)
    continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hp) (fun _ h => h)

theorem mass_inc : StrictMonoOn (mass f w p) strip :=
  primitive_incr (shell_cont hf hw hp) fun _ hx => shell_pos hf hw hp hx

theorem mass_deriv (hl : l ∈ Ioo (0:ℝ) 2) :
    HasDerivAt (mass f w p) (shell f w p l) l := primitive_deriv (shell_cont hf hw hp) hl

end TrialFlow

end PeriodicFronts
