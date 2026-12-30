module
public import Solutions.GaugeFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Equations and data of a linear variation on one passage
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


def Driven (m C M : ℝ) (I : Arc) (X Z V : ℝ → ℝ) :=
  ∀ t ∈ Icc I.start I.stop, ∃ L ∈ Icc m 7, |V t+L*X t| ≤ C*(|Z t|+M)

structure LinearLeg (m C M η ρ : ℝ) (I : Arc) (a b c : ℝ)
    (X Z V R : ℝ → ℝ) : Prop where
  path : Route m η I a b c
  cond : Conditions m C η ρ
  const_pos : 0 < C
  error_nn : 0 ≤ M
  driver : Driven m C M I X Z V
  cx : Continuous X
  cz : Continuous Z
  start : X I.start = 0
  finish : X a = 0
  zero : ∀ {t}, t ∈ Icc a I.stop → X t = 0
  affine : ∀ {t}, t ∈ Icc I.start a → Z t = interpolate I a (Z I.start) (Z a) t
  early : ∀ {t}, t ∈ Ioc I.start a → V t+R t*I.v t = (Z a-Z I.start)/I.rise a*I.v t
  late : ∀ {t}, t ∈ Ioc a I.stop → R t = -Z t / I.h t
  dx : ∀ {t}, t ∈ Ioo I.start a →
    HasDerivAt X ((Z t - Passage.D (I.x t)*X t + R t*I.h t)/(5*η)) t
  dz : ∀ {t}, t ∈ Ioo a I.stop → HasDerivAt Z (V t-I.v t*(Z t/I.h t)) t

theorem Track.leg (h : Track H₀ W k K ε η s P f) (ht : H₀.P.hit (j+1) ≤ s)
    (hc : Conditions (k/2) C η ρ) (hp : 0 < C) (hm : 0 ≤ M)
    (hd : Driven (k/2) C M (H₀.left j) (Xv H₀ ε P f j) (Zv H₀ ε P f j) (Vv H₀ ε P f j)) :
    LinearLeg (k/2) C M η ρ (H₀.left j) (H₀.a j) (H₀.b j) (H₀.c j)
      (Xv H₀ ε P f j) (Zv H₀ ε P f j) (Vv H₀ ε P f j) (rate f) := by
  refine ⟨(h.pair j).fst,hc,hp,hm,hd,h.cx j,h.cz j,h.zero_start j,h.zero_end j,
    fun hu => h.zero_post hu,fun hu => h.affine hu,fun hu => h.rate_land hu,
    fun hu => h.post_rate_eq hu (hu.2.trans ht),
    fun hu => h.dx hu (hu.2.le.trans ((time h.toReference j).2.le.trans ht)),?_⟩
  intro t hu
  exact (h.dz hu (hu.2.le.trans ht)).congr_deriv (by ring)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
