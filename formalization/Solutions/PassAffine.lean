module
public import Solutions.PassLandBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An affine lower estimate over the last half of the normalized rise
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

def ramp (m C : ℝ) := 2*(sizeX m C+1)
def penalty (m C : ℝ) := 600*sizeRate m C+100*ramp m C
def line (m C N q η θ : ℝ) :=
  q/300 - ramp m C*(1-θ)*N - penalty m C*η*N

theorem ramp_ge (hm : 0 < m) (hC : 0 < C) : 2 ≤ ramp m C := by
  unfold ramp
  linarith only [sizeX_pos hm hC]

theorem ramp_pos (hm : 0 < m) (hC : 0 < C) : 0 < ramp m C :=
  lt_of_lt_of_le (by norm_num) (ramp_ge hm hC)

theorem penalty_pos (hm : 0 < m) (hC : 0 < C) : 0 < penalty m C :=
  add_pos (mul_pos (by norm_num) (sizeRate_pos hm hC)) (mul_pos (by norm_num) (ramp_pos hm hC))

theorem line_half (hm : 0 < m) (hC : 0 < C) (hη : 0 < η) (hN : 0 ≤ N) (hq : q ≤ N) :
    line m C N q η (1/2) ≤ -(sizeX m C*N) := by
  have hp := mul_nonneg (mul_pos (penalty_pos hm hC) hη).le hN
  unfold line ramp
  linarith only [hp,hq,hN]

theorem line_slope (hm : 0 < m) (hC : 0 < C) (hη : 0 < η) (hN : 0 ≤ N) (hq : 0 ≤ q)
    (hθ : θ ≤ 1) (hA : A ∈ Icc (1:ℝ) 300) (hx : x ≤ line m C N q η θ) :
    A*x ≤ q - 2*(1-θ)*N - penalty m C*η*N := by
  apply (mul_le_mul_of_nonneg_left hx (by linarith only [hA.1])).trans
  have hp := mul_nonneg (mul_pos (penalty_pos hm hC) hη).le hN
  have hw := mul_nonneg (sub_nonneg.mpr hθ) hN
  have hr := mul_le_mul_of_nonneg_right (ramp_ge hm hC) hw
  have hd := mul_le_mul_of_nonneg_left hA.1 (mul_nonneg (ramp_pos hm hC).le hw)
  unfold line
  linarith only [hr,hd,mul_le_mul_of_nonneg_right hA.2 hq,mul_le_mul_of_nonneg_right hA.1 hp]

theorem line_rate (hm : 0 < m) (hC : 0 < C) (hη : 0 < η) (hN : 0 ≤ N) (hq : 0 ≤ q)
    (hθ : θ ≤ 1) (hA : A ∈ Icc (1:ℝ) 300) (hx : x ≤ line m C N q η θ)
    (hz : q-2*(1-θ)*N ≤ z) (hw : |w| ≤ 600*sizeRate m C*η*N) (hv : v ≤ 20) :
    ramp m C*v*N ≤ (z-A*x+w)/(5*η) := by
  have hh := line_slope hm hC hη hN hq hθ hA hx
  rw [le_div_iff₀ (by positivity)]
  unfold penalty at hh
  have hv' := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_pos (ramp_pos hm hC) hη).le hN)
  linarith only [hh,hv',hz,(abs_le.mp hw).1]

theorem line_deriv (m C N q η : ℝ) (hd : HasDerivAt g v t) :
    HasDerivAt (fun s => line m C N q η (g s)) (ramp m C*v*N) t := by
  refine (((((hd.const_sub 1).const_mul (ramp m C)).mul_const N).const_sub
    (q/300)).sub_const (penalty m C*η*N)).congr_deriv ?_
  ring

theorem orient (x : ℝ) : ∃ i : ℝ, |i| = 1 ∧ i*x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,abs_one,by rw [abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩

end Passage

end PeriodicFronts
