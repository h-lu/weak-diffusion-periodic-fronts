module
public import Solutions.GridPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A grid predicate for the dimensional pressure threshold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}

def pressureOK (lo sc n : ℕ) : Bool := decide
  (8*base ≤ sc ∧ 10*sc ≤ 29*lo ∧
    (169*sc+347*((n+1)*base))*2^n + 500*sc ≤ (500*lo+245*base)*2^n)

theorem pressure_ok (hp : pressureOK lo sc n = true) (hx : val lo ≤ X) :
    Threshold X (val sc) := by
  unfold pressureOK at hp
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hp
  have ha' := mono ha
  have hb' := mono hb
  rw [factor,one,Nat.cast_ofNat] at ha'
  rw [factor,factor,Nat.cast_ofNat,Nat.cast_ofNat] at hb'
  apply threshold n (by linarith only [ha']) (by linarith only [hb',hx])
  have hh := mono hc
  rw [add,mul_comm (169*sc+347*((n+1)*base)),mul_comm (500*lo+245*base)] at hh
  rw [factor,factor,factor,add,add,factor,factor,factor,factor,factor,one] at hh
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hh
  have hg : 0 < (2:ℝ)^n := by positivity
  rw [← le_sub_iff_add_le',div_le_iff₀ hg]
  linarith only [hh,mul_le_mul_of_nonneg_right hx hg.le]

end Grid

end PeriodicFronts
