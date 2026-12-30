module
public import Solutions.GridAmountEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A second slope estimate without a projected pressure denominator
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

theorem room_square (hr : 0 < r) (hb : 0 < b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hk : a^2 ≤ k*r) (ht : t^2*b = r*ρ)
    (he : r*(c*x) ≤ a*s*t*u) :
    b*c^2*x^2 ≤ k*s^2*ρ*u^2 := by
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hr.le (mul_nonneg hc hx)) he 2) hb.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  calc
    _ = (r*(c*x))^2*b := by ring
    _ ≤ _ := h₁
    _ = a^2*(s^2*t^2*u^2*b) := by ring
    _ ≤ k*r*(s^2*t^2*u^2*b) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = k*r*(s^2*(t^2*b)*u^2) := by ring
    _ = _ := by rw [ht]; ring

theorem room_estimate (hp : Recur.Peak d w G)
    (ho : TrialFlow.project d (G 0) w < center d (G 0) w)
    (hk : JointMass.amount d (G 0)^2 ≤ k*(1-(G 0).z sLow)) :
    let f := G 0
    (1+f.z sLow)*coefficient d f w^2*|TrialFlow.project d f w-center d f w|^2 ≤
      k*correction (1-f.z sLow)^2*capLength d*(TrialFlow.trial d f w).No^2 := by
  have hf := hp.occurs.1 0
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  have hz := hf.level low_band
  exact room_square (sub_pos.mpr hz.2) (add_pos_of_pos_of_nonneg zero_lt_one hz.1)
    (coefficient_pos hp.near hf hp.speed).le (abs_nonneg _) hk
    (transfer_eq hp.near hf) (discounted_transfer hp.near hf hp.speed hr ho)

def Band.correction (R : Band) := 1+R.scale 1 2+(R*R).scale 1 4

theorem Hit.correction (hr : Hit R r) : Hit R.correction (Grid.correction r) := by
  have he := (exact_one.add (hr.quot 2)).add (hr.sq.quot 4)
  norm_num only [Nat.cast_ofNat] at he
  exact he

end Grid

end PeriodicFronts
