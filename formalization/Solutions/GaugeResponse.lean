module
public import Solutions.GaugeCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Complete response of a frozen slice and removal of the common constant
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

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

open Reset


def turnForcing (F : Shape) (f : ℝ → ℝ) (x s : ℝ) :=
  Twin.response F (prior f) x s - (F.P s x)^2*(2*B x*density f x)

namespace Slice
variable (hg : Slice f C)
include hg

theorem prior_cont : ContinuousOn (prior f) openLevels :=
  continuousOn_const.mul (Mix.diff_smooth hg.smooth).continuousOn

theorem turnForcing_cont (hf : F.Valid d) (hx : x ∈ levels) :
    ContinuousOn (turnForcing F f x) band :=
  (response_cont hf hg.prior_cont hx).sub (((hf.P_cont hx).pow 2).mul continuousOn_const)

theorem recover (hx : x ∈ openLevels) : Green.flux (potential f) x = deriv f x := by
  have hd := (B_deriv x).fun_mul (Mix.diff (potential_smooth hg.smooth) hx)
  refine HasDerivAt.unique (f := f) (hd.congr_of_eventuallyEq ?_) (Mix.diff hg.smooth hx)
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (mul_div_cancel₀ (f y) (B_pos hy).ne').symm

theorem dual (hx : x ∈ levels) : Green.dual (potential f) x = density f x := by
  have hd : HasDerivAt (Green.flux (potential f)) (deriv (deriv f) x) x := by
    refine (Mix.twice hg.smooth (levels_open hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open hx)] with y hy
    exact hg.recover hy
  unfold density
  linarith only [hd.unique (hg.green.regular.flux_deriv hx)]

theorem turnForcing_integral (hs : floorS d < sLow) (hf : Anchor d w F) (hr : Law d F w v)
    (hx : x ∈ levels) :
    (∫ s in band, w s * F.j s * turnForcing F f x s) =
      F.travel w * linear F w (potential f) x +
      2*F.mean w 0*Moving.form w (traceValue F (prior f)) := by
  have he := response_identity hs hf hr.speed hg.prior_cont hx
  have hu : Reset.sample F w (Twin.profile (prior f)) x = Reset.sample F w (potential f) x :=
    act_congr (fun _ ht => hg.profile_eq (Z_mem hr.valid ht)) F w x
  rw [hu] at he
  have ht := hr.valid.travel_cont hr.speed
  have hi : IntegrableOn (fun s => w s * F.j s * Twin.response F (prior f) x s) band :=
    (ht.mul (response_cont hr.valid hg.prior_cont hx)).integrableOn_compact (μ := volume) isCompact_Icc
  have hj : IntegrableOn (fun s => w s * F.j s * (F.P s x)^2) band :=
    (ht.mul ((hr.valid.P_cont hx).pow 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have hq : (∫ s in band, w s * F.j s * (F.P s x)^2) = F.travel w * F.second w x := by
    rw [Shape.second,mul_div_cancel₀ _ (hr.valid.travel_pos hr.speed).ne']
  simp only [turnForcing,mul_sub,← mul_assoc (_ * F.j _) _ _]
  rw [integral_sub hi (hj.mul_const _),integral_mul_const,hq,hr.generator hg.green.regular hx,
    hg.dual hx]
  unfold Reset.factor at he ⊢
  linarith only [he]

end Slice

end Gauge

end PastFlow

end Attract

end PeriodicFronts
