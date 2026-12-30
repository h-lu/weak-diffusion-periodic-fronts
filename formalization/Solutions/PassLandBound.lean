module
public import Solutions.PassBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Control on landing even during the initial reversal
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

theorem Balance.damping (hb : Balance m C N x u) (hm : 0 < m) (hu : m ≤ 1)
    (hC : 0 < C) (hN : 0 ≤ N) (he : 0 < η) (hs : η ≤ m/100000)
    (hx : sizeX m C*N < |x|) (hz : |z| ≤ N) (ha : 1 ≤ A) (hv : v ≤ 100*η) :
    x*((z-A*x+u*v)/(5*η)) ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := hb.sign hm hu hx
  have h₃ : x*u*v ≤ x^2/2 := by
    have hh : v ≤ m/1000 := by linarith only [hv,hs]
    linarith only [mul_le_mul_of_nonneg_left hh h₁,h₂,sq_nonneg x]
  have h₄ : x*z ≤ x^2/2 := by
    rw [sizeX,div_mul_eq_mul_div,div_lt_iff₀ hm] at hx
    have hhh : |z| ≤ |x|/2 := by
      linarith only [hz,hx,mul_le_mul_of_nonneg_right (loss_ge hC) hN,
        mul_le_mul_of_nonneg_left hu (abs_nonneg x),hN]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hhh (abs_nonneg x)).trans
    rw [← mul_div_assoc,← sq,sq_abs]
  rw [← mul_div_assoc]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right ha (sq_nonneg x)]

namespace Comparison
variable (p' : Comparison m C M η U T a b c e j o f)
include p'

theorem slopes (ht : t ∈ Icc U.start a) : sec (T.x (f t)) (U.x t) ∈ Icc (1:ℝ) 300 :=
  sec_range (p'.snd.x_range (p'.before ht)) (p'.fst.x_range ht)

theorem x_early (hs : η ≤ m/100000) (ht : t ∈ Icc U.start a) :
    |gapX U T f t| ≤ sizeX m C*total U T a e M := by
  have hp := p'.fst.pos
  have h₁ : gapX U T f U.start = 0 := by
    rw [gapX,p'.start,p'.fst.beginX,p'.snd.beginX,sub_self]
  refine stay_abs ht.1 (p'.gapX_cont.mono (Icc_subset_Icc_right
      (ht.2.trans p'.fst.time.2.le))) ?_ ?_
  · rw [h₁,abs_zero]
    exact mul_nonneg (sizeX_pos hp p'.const_pos).le p'.total_nn
  intro s hts hx
  have hi : s ∈ Ioo U.start a := ⟨hts.1,hts.2.trans_le ht.2⟩
  have hj := Ioo_subset_Icc_self hi
  have hz := (le_add_of_nonneg_right p'.error_nn).trans (p'.early hj)
  exact ⟨_,p'.dgapX hi,(p'.balance hi).damping hp p'.fst.small p'.const_pos
    p'.total_nn p'.fst.relax hs hx hz (p'.slopes hj).1 (p'.snd.h_upper (p'.before hj))⟩

theorem rate_early (hs : η ≤ m/100000) (ht : t ∈ Ioo U.start a) :
    |deriv f t-1| ≤ sizeRate m C*total U T a e M :=
  (p'.balance ht).bound p'.fst.pos (p'.x_early hs (Ioo_subset_Icc_self ht))

theorem late_error (hs : η ≤ m/100000) (ht : t ∈ Ioo U.start a)
    (hl : 1/2 ≤ U.phase a t) (hi : |i| = 1) :
    |i*(deriv f t-1)*T.h (f t)| ≤
      600*sizeRate m C*η*total U T a e M := by
  have hj := Ioo_subset_Icc_self ht
  have hh := p'.snd.late_phase (p'.before hj) (by rw [p'.phase _ hj]; exact hl)
  have hu := p'.rate_early hs ht
  rw [abs_mul,abs_mul,hi,one_mul]
  apply (mul_le_mul hu hh (abs_nonneg _) ((abs_nonneg _).trans hu)).trans
  exact le_of_eq (by ring)

end Comparison

end Passage

end PeriodicFronts
