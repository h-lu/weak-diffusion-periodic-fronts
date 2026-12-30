module
public import Solutions.GaugePhaseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common finite bound for all earlier matched passages at fixed parameters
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

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def Bounded (l C : ℝ) (P : Mode) : Prop := ∀ t ≤ l, P.Jets C t

theorem left_arrival (h : Reference H₀ W k K ε η) (s : ℝ) :
    ∃ j : ℤ, H₀.P.hit (2*j) ≤ s := by
  obtain ⟨i,hi⟩ := h.fst.contains s
  exact ⟨i/2,(h.fst.inc.monotone (by omega : 2*(i/2) ≤ i)).trans hi.1⟩

theorem previous_le (h : Reference H₀ W k K ε η) (ht : t ≤ H₀.P.hit j) :
    ∃ i, i < j ∧ t ∈ Ioc (H₀.P.hit i) (H₀.P.hit (i+1)) := by
  obtain ⟨i,hi⟩ := previous h t
  exact ⟨i,h.fst.inc.lt_iff_lt.mp (hi.1.trans_le ht),hi⟩

theorem Track.bounded (h : Track H₀ W k K ε η s P f) (hs : H₀.P.hit j ≤ s) :
    ∃ C > (0:ℝ), Bounded (H₀.P.hit j) C (matched H₀ ε P f) := by
  have hw : 0 < W.long := W.pos.trans_le
    ((h.fst.duration j).1.trans (h.fst.duration j).2)
  obtain ⟨C,hC,hc⟩ := h.past_jets hw
  obtain ⟨M,hM,hj⟩ := h.neutral_jets
  have hp := shiftBound_pos h.pos hC hM
  refine ⟨C+shiftBound k C M*M,by positivity,fun t ht => ?_⟩
  obtain ⟨i,hi,hu⟩ := previous_le h.toReference ht
  obtain ⟨b,hb⟩ := hc (H₀.P.hit (i+1)) ((h.fst.inc.monotone (by omega : i+1 ≤ j)).trans hs)
  have ha (u : ℝ) (hu : u ∈ H₀.P.legSet i) :
      (P.change (neutral H₀ ε) (fun _ => b)).Jets C u :=
    hb u ⟨by linarith only [hu.1,(h.fst.duration i).2],hu.2⟩
  have hv : t ∈ H₀.P.legSet i := Ioc_subset_Icc_self hu
  have hh := h.phase_bound hC hM ha hj hv
  unfold matched
  rw [← Mode.rebase P (neutral H₀ ε) b f]
  exact (ha t hv).change (hj t) (h.raw.combine (h.law s) b).toRegular (h.law s).toRegular
    hh hp.le

theorem Track.regular_space (h : Track H₀ W k K ε η s P f) (t : ℝ) :
    Mix.Smooth ((matched H₀ ε P f).G t) :=
  (h.raw.space t).add (contDiffOn_const.mul ((h.law s).space t))

theorem Track.primitive_cont (h : Track H₀ W k K ε η s P f) (S : Set ℝ) :
    ContinuousOn (Function.uncurry (matched H₀ ε P f).G) (S ×ˢ openLevels) :=
  (h.raw.cont S).add ((h.continuous.comp continuous_fst).continuousOn.mul ((h.law s).cont S))


end Gauge

end PastFlow

end Attract

end PeriodicFronts
