module
public import Solutions.MassCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform coercivity constant for the physical two-component dissipation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Dissipation

/-- The constant holds simultaneously for every instantaneous choice of
coefficients satisfying the Schur test. There is no chosen eigenbasis. -/
theorem schur {a r C : ℝ} (ha : 0 ≤ a) (hc : 1/4 ≤ C)
    (hr : a + r^2 / C ≤ 31/32) (x y : ℝ) :
    -(1-a)*x^2 + 2*r*x*y - C*y^2 ≤ -(x^2+y^2)/256 := by
  have hp : 0 < C := by linarith only [hc]
  have hk : r^2 ≤ (31/32 - a)*C := (div_le_iff₀ hp).mp (by linarith only [hr])
  have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg x)
  have hu := mul_nonneg (mul_nonneg ha hp.le) (sq_nonneg x)
  have hv := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) hp.le) (sq_nonneg y)
  have hw := sq_nonneg (64*r*x - 63*C*y)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hw,hm,hu,hv,mul_nonneg hp.le (sq_nonneg x)]

theorem outside_gap {E : ℝ} (he : E ≤ 1 / sqrt 2) : 1/4 ≤ 1-E := by
  have hs : 4/3 ≤ sqrt 2 := by
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg (2:ℝ)]
  have h : 1 / sqrt 2 ≤ 3/4 := by
    rw [div_le_iff₀ (by positivity : 0 < sqrt 2)]
    linarith only [hs]
  linarith only [he,h]

end Dissipation

theorem Plan.Controlled.strict {b : Trial} {v : ℝ} (h : Controlled b)
    (he : b.Eo ≤ 1 / sqrt 2) (hb : |b.boundary| ≤ b.Eo * b.No ^ 2)
    (hd : 2*v = -b.Ni^2 - b.No^2 - b.boundary +
      2*(b.first + b.second + b.third + b.fourth)) :
    v ≤ -(b.Ni^2 + b.No^2)/512 := by
  obtain ⟨a,a',α,J,J₀,T,ha,ha',_,_,_,_,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hs := Dissipation.schur (add_nonneg ha ha') (Dissipation.outside_gap he)
    h₅ b.Ni b.No
  linarith only [hs,hd,(abs_le.mp hb).1,h₁,h₂,h₃,h₄]

variable {A : ℝ → Trial}

theorem Plan.Entropy.diff (h : Entropy A) :
    Differentiable ℝ (fun s => (A s).H) :=
  fun s => (h.2.1 s).2.2.2.2.2.1

theorem Plan.Entropy.strict (h : Entropy A) (hc : ∀ s, Controlled (A s)) (s : ℝ) :
    deriv (fun u => (A u).H) s ≤ -((A s).Ni^2 + (A s).No^2)/512 := by
  obtain ⟨_,_,_,he,hb,_,hd⟩ := h.2.1 s
  exact (hc s).strict he hb hd

theorem Plan.Entropy.antitone (h : Entropy A) (hc : ∀ s, Controlled (A s)) :
    Antitone (fun u => (A u).H) := by
  apply antitone_of_deriv_nonpos h.diff
  intro s
  exact (h.strict hc s).trans (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))

end PeriodicFronts
