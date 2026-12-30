module
public import Solutions.GeometricTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Data at distance at least six
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Zone (d : ℝ) (f : Shape) (w : ℝ → ℝ) : Prop where
  near : Near d
  valid : f.Valid d
  speed : Speed w
  regular : Regular f w
  far : 6 ≤ distance (f.z sLow)
  size : gap d ≤ 127/50*(1-f.z sLow)

theorem six_exp : 400 ≤ exp 6 := by
  rw [show (6:ℝ) = (↑(6:ℕ) : ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact (by norm_num : (400:ℝ) ≤ (2.7182818283:ℝ)^6).trans
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)

theorem growth (hx : 6 ≤ X) : 400*X ≤ 6*exp X := by
  have hh := mul_le_mul six_exp (add_one_le_exp (X-6))
    (by linarith only [hx] : 0 ≤ X-6+1) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith only [hh,hx]

theorem length (hz : z ∈ levels) (hx : 6 ≤ distance z) :
    distance z ^ 2 * (1-z) ≤ 1/2200 := by
  have hh := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ 400*distance z) (growth hx) 2
  rw [mul_pow (6:ℝ),← exp_nat_mul,Nat.cast_ofNat] at hh
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz.2.le)
  linarith only [he,EndGap.exponential hz,hz.2]

theorem short (hz : z ∈ levels) (hx : 6 ≤ distance z) : 1-z ≤ 1/79000 := by
  linarith only [length hz hx,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num) hx 2) (sub_nonneg.mpr hz.2.le)]

theorem of_peak (hp : Recur.Peak d w G) (hx : 6 ≤ distance ((G 0).z sLow)) :
    Zone d (G 0) w := by
  have hf := hp.occurs.1 0
  have hz := hf.level low_band
  have hv := gap_le hf hp.speed (fun _ => EndGap.floor hp.near hp.speed hp.occurs 0)
  have hi := ShortCrossing.average_limit hp.near hp.speed hp.occurs 0
    (left_mem_Ico.mpr hz.2)
  rw [JointMass.average,div_le_iff₀ (sub_pos.mpr hz.2)] at hi
  have ht : ShortCrossing.limit d ≤ 127/50 := by
    rw [ShortCrossing.limit]
    linarith only [short hz hx,hv]
  refine ⟨hp.near,hf,hp.speed,occurs_regular hp.occurs hp.near.low hp.speed 0,hx,?_⟩
  linarith only [hi,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hz.2.le),
    JointMass.tail_crossing hf,mul_nonneg (JointMass.tariff_pos hf).le
      (sq_nonneg (1-(G 0).z sLow))]

end HighZone

end PeriodicFronts
