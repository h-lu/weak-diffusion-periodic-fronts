module
public import Solutions.RecurEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A positive maximum must have nonzero gradient cost and exact response balance
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

structure Peak (d : ℝ) (w : ℝ → ℝ) (G : ℝ → Shape) : Prop where
  near : Near d
  speed : Speed w
  realized : ∃ W k M, Family d W k M G
  positive : 0 < (TrialFlow.trial d (G 0) w).H
  highest : ∀ t, (TrialFlow.trial d (G t) w).H ≤ (TrialFlow.trial d (G 0) w).H

@[simp] theorem rescaled_zero : TrialFlow.rescaled 0 = 0 := by simp [TrialFlow.rescaled]

theorem Family.max_entropy (h : Family d W k M G) (hn : Near d) (hw : Speed w)
    (t : ℝ) (hp : 0 < (TrialFlow.trial d (G t) w).H) :
    ∃ U, Peak d w U := by
  obtain ⟨U,hU,hh⟩ := h.extreme (J := fun f => (TrialFlow.trial d f w).H) hn.low
    (fun _ _ hc => hc.entropy hw hn 0)
  exact ⟨U,hn,hw,⟨_,_,_,hU⟩,hp.trans_le (hh G h t),hh U hU⟩

theorem peak_of_positive (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ)
    (hp : 0 < (TrialFlow.trial d (G t) w).H) :
    ∃ U, Peak d w U := by
  obtain ⟨A,W,k,M,H,h,he⟩ := ho.extract hn.low
  rw [← Transfer.H_eq (he t) d w] at hp
  exact Family.max_entropy (show Family d W k M H from ⟨_,h⟩) hn hw t hp

namespace Peak
variable (h : Peak d w G)
include h

theorem occurs : Occurs d G := by
  obtain ⟨_,_,_,he⟩ := h.realized
  exact he.occurs

theorem cost : let b := TrialFlow.trial d (G 0) w
    0 < b.Ni^2 + b.No^2 := by
  obtain ⟨C,hC,he⟩ := uniform_control h.near h.speed h.occurs
  have hb := he 0
  simp only [along,rescaled_zero] at hb
  exact pos_of_mul_pos_right ((sq_pos_of_pos h.positive).trans_le hb) hC.le

theorem top : IsLocalMax (fun u => (along d G w u).H) 0 :=
  Eventually.of_forall fun u => by
    simp only [along,rescaled_zero]
    exact h.highest _

theorem balance : let b := TrialFlow.trial d (G 0) w
    2 * (b.first + b.second + b.third + b.fourth) =
      b.Ni^2 + b.No^2 + b.boundary := by
  have he := h.top.hasDerivAt_eq_zero (realized_identity h.near h.speed h.occurs 0)
  simp only [along,rescaled_zero] at he
  dsimp only
  linarith only [he]

theorem zero_rate : let b := TrialFlow.trial d (G 0) w
    payoffRate d (G 0) w b.c b.h = 0 := by
  obtain ⟨_,_,_,A,ha⟩ := h.realized
  have he := h.top.hasDerivAt_eq_zero (entropy_rate ha h.near h.speed 0)
  simp only [centerAt,path,rescaled_zero] at he
  exact he

theorem threshold : let b := TrialFlow.trial d (G 0) w
    b.Ni^2 + (1-b.Eo)*b.No^2 ≤ 2 * (b.first + b.second + b.third + b.fourth) := by
  have hb := (realized_boundary h.near h.speed h.occurs 0).2.2.2.2
  simp only [along,rescaled_zero] at hb
  dsimp only
  rw [h.balance]
  linarith only [(abs_le.mp hb).1]

end Peak

end Recur

end PeriodicFronts
