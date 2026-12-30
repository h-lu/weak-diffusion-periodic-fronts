module
public import Solutions.ModeWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction to variations over the prepared periodic reference in level coordinates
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}


def neutral (H : Twin.Coupling d) (ε : ℝ) := tangent ε (electric H.P.Y) H.P.Q

structure Reference (H : Twin.Coupling d) (W : Window) (k K ε η : ℝ) : Prop
    extends Twin.Coupling.Good H W W k K ε η where
  diag : Diagonal H
  profile : ∃ n : ST, FullProfile ε H.P.Y n ∧ H.P.Q = quantile d n ∧ H.P.z = crossLevel d n
  first : ∃ T, FirstReturn W ε η H.P.Y T

structure Problem (H : Twin.Coupling d) (W : Window) (k K ε η s : ℝ) (P : Mode) : Prop
    extends Reference H W k K ε η where
  raw : P.Equation ε η s (electric H.P.Y) H.P.Q H.P.z
  windows : P.Windows (neutral H ε) s
  free : ∀ l, P.Free l (neutral H ε)

theorem Reference.law (h : Reference D₀ W k K ε η) (s : ℝ) :
    (neutral D₀ ε).Equation ε η s (electric D₀.P.Y) D₀.P.Q D₀.P.z := by
  obtain ⟨n,hn,hq,hz⟩ := h.profile
  obtain ⟨T,hT⟩ := h.first
  rw [neutral,hq,hz]
  exact tangent_equation hn hT.1.1 h.visc h.relax s

theorem Reference.speed (h : Reference D₀ W k K ε η) :
    (neutral D₀ ε).SpeedBand D₀.P.z := by
  obtain ⟨T,hT⟩ := h.first
  exact speed_band h.toGood hT

theorem Reference.level (h : Reference D₀ W k K ε η) (t : ℝ) : D₀.P.z t ∈ openLevels :=
  levels_open (h.read₁ t).data.level

theorem Reference.localized (h : Reference D₀ W k K ε η) : (neutral D₀ ε).Localized :=
  frame_localized (h.frame₁ 0) h.pos h.visc

theorem Variation.problem (h : Variation ε η T s Φ n P) (hp : FirstReturn W ε η Φ T)
    (h₀ : Twin.Prepared d W W k K ε η) :
    ∃ H : Twin.Coupling d, Problem H W k K ε η s P := by
  obtain ⟨H,hg,hd,rfl,hq,hz⟩ := diagonal_series hp h.profile h₀
  have hr : Reference H W k K ε η := ⟨hg,hd,⟨n,h.profile,hq,hz⟩,T,hp⟩
  have ha : P.Aligned T s (neutral H ε) := by rw [neutral,hq]; exact h.bounded
  refine ⟨H,hr,?_,ha.windows hp.2.2.1.1 hr.speed hr.level hr.localized,?_⟩
  · rw [hq,hz]
    exact h.law
  rw [neutral,hq]
  exact h.earlier hp h₀

def NoModes (d : ℝ) :=
  ∀ W : Window, ∀ k K : ℝ, Small fun ε η =>
    ∀ (H : Twin.Coupling d) (s : ℝ) (P : Mode), ¬ Problem H W k K ε η s P

theorem NoModes.no_histories (h : NoModes d) (hs : floorS d < sLow) : NoHistories d := by
  intro W
  obtain ⟨k,K,hp⟩ := Twin.prepare hs W W
  obtain ⟨m,M,C,hm,_,_,ht⟩ := tails_goal d hs W
  refine ((hp.and ht).and (h W k K)).imp ?_
  intro ε η _ _ hh hε hη Φ T ha hv ho
  obtain ⟨s,n,P,hu⟩ := variation_of_obstruction hε hη ha hv hm (hh.1.2 _ _ ha).2 ho
  obtain ⟨H,hH⟩ := hu.problem ha hh.1.1
  exact hh.2 H s P hH

theorem reduce_to_modes (hn : NearRigidityGoal) (hh : ∀ d : ℝ, floorS d < sLow → NoModes d) :
    Classification ∧ Stability :=
  reduce_to_histories hn (fun d hs => (hh d hs).no_histories hs)


end PastFlow

end Attract

end PeriodicFronts
