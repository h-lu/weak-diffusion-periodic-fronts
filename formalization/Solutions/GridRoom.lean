module
public import Solutions.GridBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using the boundary pressure floor to improve the transfer factor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}
variable {D : LineTest} {width₀ : ℕ}

def correction (r : ℝ) := 1+r/2+r^2/4

theorem room_algebra (hr : 0 < r) (hb : 0 < b) (he : b = 2-r)
    (hf : r+r^2/4-p*a ≤ x) (hu : r ≤ p*b*a) :
    2*r-b*x ≤ p*b*a*correction r := by
  have hl := mul_le_mul_of_nonneg_right hu (show 0 ≤ r/2+r^2/4 by positivity)
  rw [he] at hl ⊢
  have hg := mul_le_mul_of_nonneg_left hf hb.le
  rw [he] at hg
  unfold correction
  linarith only [hl,hg]

theorem room_bound (hf : f.Valid d) (hw : Speed w)
    (ho : TrialFlow.project d f w < center d f w) :
    let p := TrialFlow.project d f w
    LowerPrice.room d f w p ≤
      p*(1+f.z sLow)*JointMass.amount d f*correction (1-f.z sLow) := by
  have hz := hf.level low_band
  have hb := CutCost.project_below hf hw ho (right_mem_Icc.mpr hz.1)
  have hp := project_pos (d := d) hf hw
  have hm := LowerPrice.mass_floor hf hw hz hp
  refine room_algebra (r := 1-f.z sLow) (sub_pos.mpr hz.2) (add_pos_of_pos_of_nonneg one_pos hz.1)
    (by ring) ?_ (LowerPrice.boundary_floor hf hw hb)
  unfold LowerPrice.deficit JointMass.amount
  linarith only [hm]

theorem discounted_transfer (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
    (ho : TrialFlow.project d f w < center d f w) :
    (1-f.z sLow)*(coefficient d f w*|TrialFlow.project d f w-center d f w|) ≤
      JointMass.amount d f*correction (1-f.z sLow)*LowerPrice.transfer d f*
      (TrialFlow.trial d f w).No := by
  have hp := project_pos (d := d) hf hw
  have hz := hf.level low_band
  have hh := CutCost.project_below hf hw ho (right_mem_Icc.mpr hz.1)
  have ha := LowerPrice.estimate hn hf hw hr ho le_rfl hh
  simp only [LowerPrice.required,sub_self,mul_zero,add_zero] at ha
  have ht := mul_pos hp (add_pos_of_pos_of_nonneg one_pos hz.1)
  have hb := ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (room_bound hf hw ho) (show 0 ≤ LowerPrice.transfer d f from sqrt_nonneg _))
    (CutCost.No_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left (displacement hn hf hw)
    (sub_nonneg.mpr hz.2.le)).trans ?_
  apply le_of_mul_le_mul_left _ ht
  unfold LowerPrice.length at hb
  linarith only [hb]

end Grid

end PeriodicFronts
