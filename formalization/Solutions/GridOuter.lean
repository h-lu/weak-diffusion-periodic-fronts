module
public import Solutions.GridSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The grid tests for both outer estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

def cubicDown (i : ℕ) := base+i+downRate (downMul i i) 1 2+downRate (cubeDown i) 1 6

theorem cubic_down (i : ℕ) : val (cubicDown i) ≤ cubic (val i) := by
  have ha := low_rate (downMul i i) 1 2
  have hb := low_rate (cubeDown i) 1 6
  simp only [Nat.cast_one,Nat.cast_ofNat] at ha hb
  simp only [cubic,cubicDown,add,one]
  linarith only [ha,hb,lo_mul i i,cube_down i]

def Slab.outerOK (S : Slab) : Bool := decide (
    6*base ≤ S.lo ∧ S.radius ≤ base ∧
    point 850 ≤ downMul S.radius (cubicDown (S.lo-6*base)) ∧
    113*S.radius+119*upMul S.radius S.radius ≤ 8*downMul S.tail S.tail)

theorem outer_ok (ho : S.outerOK = true) :
    6+val (S.lo-6*base) = val S.lo ∧ val S.radius ∈ Icc (0:ℝ) 1 ∧
    85/10000 ≤ val S.radius*cubic (val (S.lo-6*base)) ∧
    val S.radius*(113+119*val S.radius) ≤ 8*val S.tail^2 := by
  unfold Slab.outerOK at ho
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true ho
  refine ⟨?_,⟨nn _,(mono hb).trans_eq one⟩,?_,?_⟩
  · rw [sub ha,factor,one,Nat.cast_ofNat]
    ring
  · have he := (mono hc).trans (mul_low le_rfl (cubic_down _))
    rw [single] at he
    norm_num at he ⊢
    exact he
  · have he := mono hd
    simp only [add,factor,Nat.cast_ofNat] at he
    linarith only [he,lo_mul S.tail S.tail,hi_mul S.radius S.radius]

end Grid

end PeriodicFronts
