module
public import Solutions.GaugeScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized histories ending at an actual left arrival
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


structure Sample (d : ℝ) where
  H : Twin.Coupling d
  ε : ℝ
  η : ℝ
  s : ℝ
  raw : Mode
  clock : ℝ → ℝ
  last : ℤ

namespace Sample
variable {A₀ : Sample d}

def cutoff (A : Sample d) := A.H.P.hit (2*A.last)
def variation (A : Sample d) := matched A.H A.ε A.raw A.clock
def speed (A : Sample d) := rate A.clock
def obs (A : Sample d) := A.variation.read A.H.P.z

structure Valid (A : Sample d) (W : Window) (k K : ℝ) : Prop
    extends Track A.H W k K A.ε A.η A.s A.raw A.clock where
  past : A.cutoff ≤ A.s
  unit : Bounded A.cutoff 1 A.variation
  minimal : ∀ C, Bounded A.cutoff C A.variation → 1 ≤ C

theorem Valid.turn (h : A₀.Valid W k K) (hj : j < 2*A₀.last) :
    A₀.H.P.hit (j+1) ≤ A₀.cutoff := h.fst.inc.monotone (by omega : j+1 ≤ 2*A₀.last)

theorem Valid.observed (h : A₀.Valid W k K) (ht : t ≤ A₀.cutoff) : |A₀.obs t| ≤ 1 :=
  read_bound (h.unit _ ht).toBound zero_le_one (h.level t)

end Sample

theorem scale_inverse (P : Mode) (ha : 0 < a) :
    (P.scale a⁻¹).scale a = P := by
  cases P
  simp only [Mode.scale,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

theorem Track.normalize (h : Track H₀ W k K ε η s P f) :
    ∃ A : Sample d, A.ε = ε ∧ A.η = η ∧ A.Valid W k K := by
  obtain ⟨j,hj⟩ := left_arrival h.toReference s
  let M := matched H₀ ε P f
  let l := H₀.P.hit (2*j)
  let a := amplitude l M
  have ha : 0 < a := h.amplitude_pos hj
  obtain ⟨_,_,hb⟩ := h.bounded hj
  let S : Sample d := ⟨H₀,ε,η,s,P.scale a⁻¹,fun t => a⁻¹*f t,j⟩
  have he : S.variation = M.scale a⁻¹ := matched_scale _ _ _ _ _
  have hh := h.scale (inv_pos.mpr ha)
  refine ⟨S,rfl,rfl,hh,hj,?_,?_⟩
  · have hu : Bounded l (a⁻¹*a) (M.scale a⁻¹) :=
      hb.attained.scale h.regular_space (inv_pos.mpr ha)
    rw [he]
    rwa [inv_mul_cancel₀ ha.ne'] at hu
  intro C hc
  have hu := hc.scale hh.regular_space ha
  rw [he,scale_inverse M ha] at hu
  have hl : a ≤ a*C := hu.lower
  exact (mul_le_mul_iff_right₀ ha).mp ((mul_one a).le.trans hl)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
