module
public import Solutions.PassBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed contribution to the relative time derivative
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

def loss (C : ℝ) := 20+40*C
def sizeX (m C : ℝ) := loss C/m
def sizeRate (m C : ℝ) := (280*sizeX m C+loss C)/m

theorem loss_ge (hC : 0 < C) : 20 ≤ loss C := by unfold loss; linarith only [hC]
theorem loss_pos (hC : 0 < C) : 0 < loss C := lt_of_lt_of_le (by norm_num) (loss_ge hC)

theorem sizeX_pos (hm : 0 < m) (hC : 0 < C) : 0 < sizeX m C :=
  div_pos (loss_pos hC) hm

theorem sizeRate_pos (hm : 0 < m) (hC : 0 < C) : 0 < sizeRate m C := by
  have := sizeX_pos hm hC
  have := loss_pos hC
  unfold sizeRate
  positivity

/-- D times the derivative defect equals L times the field defect
up to the provisional endpoint and profile errors. -/
def Balance (m C N x u : ℝ) := ∃ r L, m ≤ r ∧ L ∈ Icc m 280 ∧ |r*u-L*x| ≤ loss C*N

theorem Comparison.balance (p' : Comparison m C M η U T a b c e j o f) (ht : t ∈ Ioo U.start a) :
    Balance m C (total U T a e M) (gapX U T f t) (deriv f t-1) := by
  have hi := Ioo_subset_Icc_self ht
  have hj := p'.before hi
  have hv := p'.snd.speed hj
  have hp := p'.fst.pos
  have hL := p'.fst.rise
  obtain ⟨L,hl,hh⟩ := p'.driver t (Icc_subset_Icc_right p'.fst.time.2.le hi)
  refine ⟨U.rise a*T.v (f t),U.rise a*L,
    hv.trans (le_mul_of_one_le_left (hp.le.trans hv) hL.1),
    ⟨hl.1.trans (le_mul_of_one_le_left (hp.le.trans hl.1) hL.1),
      by linarith only [mul_le_mul hL.2 hl.2 (hp.le.trans hl.1) (by norm_num)]⟩,?_⟩
  let E := T.v (f t)-U.v t+L*gapX U T f t
  have he : |E| ≤ C*total U T a e M :=
    hh.trans (mul_le_mul_of_nonneg_left (p'.early hi) p'.const_pos.le)
  have hd : |T.rise e-U.rise a| ≤ total U T a e M :=
    p'.endpoints.trans (le_add_of_nonneg_right p'.error_nn)
  have heq : U.rise a*T.v (f t)*(deriv f t-1)-U.rise a*L*gapX U T f t =
      (T.rise e-U.rise a)*U.v t-U.rise a*E := by
    unfold E
    linarith only [p'.dleft_eq ht]
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos p'.fst.rise_pos,loss]
  have h₁ := mul_le_mul hd (p'.fst.boundedV t) (abs_nonneg _) p'.total_nn
  have h₂ := mul_le_mul hL.2 he (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

namespace Balance
variable (hbal : Balance m C N x u) (hm : 0 < m)
include hbal hm

theorem bound (hx : |x| ≤ sizeX m C*N) : |u| ≤ sizeRate m C*N := by
  obtain ⟨r,L,hr,hL,he⟩ := hbal
  have hh := abs_add_le (r*u-L*x) (L*x)
  rw [sub_add_cancel,abs_mul,abs_mul,abs_of_pos (hm.trans_le hr),
    abs_of_pos (hm.trans_le hL.1)] at hh
  rw [sizeRate,div_mul_eq_mul_div,le_div_iff₀ hm]
  have hv := mul_le_mul hL.2 hx (abs_nonneg _) (by norm_num)
  linarith only [hh,he,hv,mul_le_mul_of_nonneg_right hr (abs_nonneg u)]

theorem sign (hu : m ≤ 1) (hx : sizeX m C*N < |x|) :
    0 ≤ x*u ∧ m*(x*u) ≤ 281*x^2 := by
  rw [sizeX,div_mul_eq_mul_div,div_lt_iff₀ hm] at hx
  obtain ⟨r,L,hr,hL,he⟩ := hbal
  have hp := hm.trans_le hr
  have hl : |x*(r*u-L*x)| ≤ m*x^2 := by
    rw [abs_mul]
    have he' := mul_le_mul_of_nonneg_left (he.trans hx.le) (abs_nonneg x)
    rwa [← mul_assoc,← sq,sq_abs,mul_comm (x^2) m] at he'
  have hv : 0 ≤ x*u := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [(abs_le.mp hl).1,mul_le_mul_of_nonneg_right hL.1 (sq_nonneg x)]
  exact ⟨hv,by linarith only [(abs_le.mp hl).2,mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right hL.2 (sq_nonneg x),mul_le_mul_of_nonneg_right hr hv]⟩

end Balance

end Passage

end PeriodicFronts
