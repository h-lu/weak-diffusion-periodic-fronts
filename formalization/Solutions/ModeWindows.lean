module
public import Solutions.ModeOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single phase correction over a prescribed past time interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


theorem steps_bound {α : ℕ → ℝ} (h : ∀ j, |α (j+1)-α j| ≤ M) (i j : ℕ) :
    |α i-α j| ≤ |(i:ℝ)-j| * M := by
  have hi (i j : ℕ) (hl : j ≤ i) : |α i-α j| ≤ ((i:ℝ)-j)*M := by
    induction i,hl using Nat.le_induction with
    | base => simp
    | succ i _ ih =>
      refine (abs_sub_le (α (i+1)) (α i) (α j)).trans ((add_le_add (h i) ih).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
  rcases le_total j i with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl : (j:ℝ) ≤ i))]
    exact hi _ _ hl
  rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hl : (i:ℝ) ≤ j)),neg_sub]
  exact hi _ _ hl

namespace Mode

theorem Fits.move (ha : P.Fits J C a t) (hb : |a-b| ≤ L) (hL : 0 ≤ L)
    (he : |J.e t| ≤ K) (hg : ∀ x ∈ openLevels, |J.G t x| ≤ K*√(B x)) :
    P.Fits J (C+L*K) b t := by
  have hu (u x y : ℝ) (h₁ : |u-a*x| ≤ C*y) (h₂ : |x| ≤ K*y) :
      |u-b*x| ≤ (C+L*K)*y := by
    refine (abs_sub_le u (a*x) (b*x)).trans ?_
    rw [← sub_mul,abs_mul]
    exact (add_le_add h₁ (mul_le_mul hb h₂ (abs_nonneg _) hL)).trans_eq (by ring)
  refine ⟨?_,fun x hx => hu _ _ _ (ha.2 x hx) (hg x hx)⟩
  simpa only [mul_one] using hu (P.e t) (J.e t) 1
    (by rw [mul_one]; exact ha.1) (by rw [mul_one]; exact he)

def Windows (P J : Mode) (s : ℝ) : Prop :=
  ∀ L > (0:ℝ), ∃ C > (0:ℝ), ∀ t, t ≤ s → ∃ b, ∀ u ∈ Icc (t-L) t, P.Fits J C b u

theorem Aligned.windows (h : P.Aligned T s J) (hT : 0 < T) (hs : J.SpeedBand Z)
    (hz : ∀ t, Z t ∈ openLevels) (hj : J.Localized) : P.Windows J s := by
  obtain ⟨C,M,hC,hM,b,hb⟩ := h.steps hT hs hz
  obtain ⟨K,hK,hg⟩ := hj
  obtain ⟨m,V,hm,hv⟩ := hs
  have hV := hm.trans_le ((hv 0).1.trans (hv 0).2)
  intro L hL
  let D := (L+T)/T*M
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C+D*(K+V),by positivity,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := cover_past hT (sub_nonpos.mpr ht)
  refine ⟨b j,fun u hu => ?_⟩
  obtain ⟨i,hi⟩ := cover_past hT (sub_nonpos.mpr (hu.2.trans ht))
  have hd : |b i-b j| ≤ D := by
    refine (steps_bound (fun j => (hb j).2) i j).trans (mul_le_mul_of_nonneg_right ?_ hM.le)
    rw [le_div_iff₀ hT,← abs_of_pos hT,← abs_mul,sub_mul]
    rw [abs_of_pos hT]
    exact abs_le.mpr ⟨by linarith only [hi.1,hj.2,hu.2,hL],by linarith only [hi.2,hj.1,hu.1]⟩
  refine ((hb i).1 _ hi).move hd hD.le ?_ (fun x hx => (hg u x hx).trans ?_)
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hv u).2.trans (le_add_of_nonneg_left hK.le))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) (sqrt_nonneg _)

end Mode


end PastFlow

end Attract

end PeriodicFronts
