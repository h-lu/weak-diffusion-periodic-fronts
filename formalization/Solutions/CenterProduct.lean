module
public import Solutions.ProjectPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A two-velocity reciprocal average without dividing by a pressure difference
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def pair (f : Shape) (u v s : ℝ) :=
  recip f 1 u s * recip f 1 v s

def product (f : Shape) (w : ℝ → ℝ) (u v : ℝ) :=
  avg f w (pair f u v)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem avg_sub {F J : ℝ → ℝ} (hF : ContinuousOn F band) (hJ : ContinuousOn J band) :
    avg f w (F-J) = avg f w F - avg f w J := by
  unfold avg total
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (total_int hf hw hF) (total_int hf hw hJ),sub_div]

theorem avg_scale {F : ℝ → ℝ} (hF : ContinuousOn F band) (a : ℝ) :
    avg f w (fun s => a*F s) = a*avg f w F := by
  simpa only [add_zero] using avg_affine hf hw hF a 0

omit hw in
theorem pair_cont (hu : 0 < u) (hv : 0 < v) : ContinuousOn (pair f u v) band :=
  (recip_cont hf zero_le_one hu).mul (recip_cont hf zero_le_one hv)

omit hw in
theorem pair_pos (hu : 0 < u) (hv : 0 < v) (hs : s ∈ band) : 0 < pair f u v s :=
  mul_pos (recip_pos hf zero_le_one hu hs) (recip_pos hf zero_le_one hv hs)

theorem product_pos (hu : 0 < u) (hv : 0 < v) : 0 < product f w u v :=
  (avg_const hf hw 0).symm.trans_lt
    (avg_lt hf hw continuousOn_const (pair_cont hf hu hv) (fun _ hs => pair_pos hf hu hv hs))

theorem product_eq (hu : 0 < u) (hv : 0 < v) :
    (v-u) * product f w u v = mean f w 1 u - mean f w 1 v := by
  rw [product,← avg_scale hf hw (pair_cont hf hu hv),mean,mean,
    ← avg_sub hf hw (recip_cont hf zero_le_one hu) (recip_cont hf zero_le_one hv)]
  refine avg_congr f w (fun s hs => ?_)
  have ha := trial_den hf hu hs
  have hb := trial_den hf hv hs
  simp only [Pi.sub_apply,pair,recip,one_mul]
  field_simp
  ring

theorem unit_mean (hx : x ∈ levels) :
    mean f w 1 (low f x) = press f w x * B x := by
  rw [← recover_low hf hw hx,mean_velocity hf hw (levels_open hx) (press_pos hf hw hx)]

end CenterLaw

end PeriodicFronts
