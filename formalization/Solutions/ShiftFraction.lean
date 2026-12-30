module
public import Solutions.ShiftCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact effective displacement in every pressure interval, including equal endpoints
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

def offset (f : Shape) (w : ℝ → ℝ) (u v : ℝ) := CenterLaw.effective f w u v - u

def takeUp (f : Shape) (w : ℝ → ℝ) (x a b : ℝ) :=
  offset f w (velocity f w x a) (velocity f w x b) / Sweep.reach f

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem offset_bounds (hu : 0 < u) (hv : 0 < v) :
    offset f w u v ∈ Icc 0 (avg f w (disp f)) :=
  ⟨sub_nonneg.mpr (CenterLaw.effective_bounds hf hw hu hv).1,
    sub_le_iff_le_add'.mpr (effective_avg hf hw hu hv)⟩

theorem offset_symm (hu : 0 < u) (hv : 0 < v) : offset f w u v = offset f w v u := by
  have he := CenterLaw.product_eq hf hw hu hv
  have hp := CenterLaw.product_pos hf hw hu hv
  have hs : CenterLaw.product f w v u = CenterLaw.product f w u v := by
    apply avg_congr
    exact fun s _ => mul_comm _ _
  rw [offset,offset,CenterLaw.effective,CenterLaw.effective,hs]
  field_simp
  linarith only [he]

theorem offset_mean (hu : 0 < u) (hv : 0 < v) :
    (mean f w 1 v - mean f w 1 u)*offset f w u v = mean f w 1 u*u - mean f w 1 v*v := by
  have he := CenterLaw.product_eq hf hw hu hv
  have hp := CenterLaw.product_pos hf hw hu hv
  rw [offset,CenterLaw.effective,mul_sub,← neg_sub (mean f w 1 u) (mean f w 1 v),← he,
    neg_mul,mul_assoc _ (CenterLaw.product _ _ _ _),mul_div_cancel₀ _ hp.ne']
  linarith only [congrArg (fun y => y*u) he]

theorem take_bounds (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    takeUp f w x a b ∈ Icc (0:ℝ) (52191/100000) := by
  have hi := offset_bounds hf hw (velocity_pos hf hw (levels_open hx) ha)
    (velocity_pos hf hw (levels_open hx) hb)
  exact ⟨div_nonneg hi.1 (reach_pos hf).le,
    (div_le_iff₀ (reach_pos hf)).mpr (hi.2.trans (avg_disp hf hw))⟩

theorem take_eq (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    (b-a)*takeUp f w x a b * Sweep.reach f =
      a*velocity f w x a - b*velocity f w x b := by
  have ho := levels_open hx
  have he := offset_mean hf hw (velocity_pos hf hw ho ha) (velocity_pos hf hw ho hb)
  rw [mean_velocity hf hw ho ha,mean_velocity hf hw ho hb] at he
  rw [takeUp,mul_assoc,div_mul_cancel₀ _ (reach_pos hf).ne']
  apply mul_left_cancel₀ (B_pos ho).ne'
  linarith only [he]

theorem dilation_average (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    (∫ p in a..b, dilation f w p x) = (b-a)*takeUp f w x a b * Sweep.reach f :=
  (dilation_integral hf hw hx ha hb).trans (take_eq hf hw hx ha hb).symm

end ShiftMode

end PeriodicFronts
