module
public import Solutions.JointPull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic primitive for the tail density with its right trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def average (f : Shape) (x : ℝ) := tail f x / (1-x)

def potential (f : Shape) (x : ℝ) := tail f x ^ 2 / (1-x)

def rate (f : Shape) (x : ℝ) := average f x ^ 2 - 2 * density f x * average f x

variable (hn : Near d) (hf : f.Valid d)
  (hc : ∀ y ∈ Ico (f.z sLow) 1, density f y ≤ C)
include hf

theorem potential_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (potential f) (rate f x) x := by
  have hp := sub_pos.mpr hx.2
  refine (((tail_deriv hf hx).pow 2).div ((hasDerivAt_id' x).const_sub 1) hp.ne').congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,rate,average]
  field_simp
  ring

include hn

theorem potential_left :
    Tendsto (potential f) (𝓝[>] f.z sLow) (𝓝 (potential f (f.z sLow))) := by
  have hz := hf.level low_band
  exact (potential_deriv hf (outer_pos hn hf (left_mem_Ico.mpr hz.2))).continuousAt.tendsto
    |>.mono_left nhdsWithin_le_nhds

theorem average_cont : ContinuousOn (average f) (Ico (f.z sLow) 1) :=
  (tail_cont hn hf).div (continuousOn_const.sub continuousOn_id) (fun _ hx =>
    (sub_pos.mpr hx.2).ne')

include hc

omit hn in
theorem average_bounds (hx : x ∈ Ico (f.z sLow) 1) :
    average f x ∈ Icc 0 C := by
  have hp := sub_pos.mpr hx.2
  have hb := tail_bounds hf hx hc
  exact ⟨div_nonneg hb.1 hp.le,(div_le_iff₀ hp).mpr hb.2⟩

omit hn in
theorem potential_right : Tendsto (potential f) (𝓝[<] 1) (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => C^2*(1-x)) (𝓝[<] 1) (𝓝 0) := by
    have hi : Continuous (fun x : ℝ => C^2*(1-x)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    simpa only [sub_self,mul_zero] using hi.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1) (a := (1:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hh
  filter_upwards [Ico_mem_nhdsLT (hf.level low_band).2] with x hx
  have hp := sub_pos.mpr hx.2
  have hb := tail_bounds hf hx hc
  rw [Real.norm_eq_abs,potential,abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le),div_le_iff₀ hp]
  exact (pow_le_pow_left₀ hb.1 hb.2 2).trans_eq (by ring)

theorem average_sq_int : IntegrableOn (fun x => average f x ^ 2) (Ico (f.z sLow) 1) := by
  refine bounded_int (C := C^2) ((average_cont hn hf).pow 2) (fun x hx => ?_)
  have he := average_bounds hf hc hx
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ he.1 he.2 2

end JointMass

end PeriodicFronts
