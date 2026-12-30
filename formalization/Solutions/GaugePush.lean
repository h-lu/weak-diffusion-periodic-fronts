module
public import Solutions.GaugeRegularRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Regularity and exact integration of the rescaled pressure flux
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

namespace Sample
variable {A₀ : Sample d}


def integral (A : Sample d) (l r x : ℝ) := ∫ t in Icc l r, A.push t x

namespace Valid
variable (h : A₀.Valid W k K)
include h

theorem push_cont (ht : A₀.H.regular t) (hx : x ∈ openLevels) :
    ContinuousAt (fun u => A₀.push u x) t := by
  have he : Continuous (electric A₀.H.P.Y) := (h.fst.alt.2.1.1.electric_smooth h.visc h.relax).continuous
  let G := fun u => (7*A₀.variation.e u + A₀.speed u*F (electric A₀.H.P.Y u))*B x
  have hc : ContinuousAt G t :=
    ((continuousAt_const.mul h.field_cont.continuousAt).add ((h.speed_cont ht).mul
      (continuousAt_const.mul he.continuousAt))).mul continuousAt_const
  have hd : ContinuousAt (fun u => A₀.ε*A₀.flux u x + G u) t :=
    regular_rate ht (fun _ hu => h.mass_smooth hu hx) fun u hu =>
      ordinary_of_left (h.mass_rate u hx) ((h.mass_smooth hu hx).differentiableAt (by simp))
  refine (((hd.sub hc).div_const A₀.ε).div_const (B x)).congr (Eventually.of_forall fun u => ?_)
  dsimp only [Pi.sub_apply]
  rw [add_sub_cancel_right,mul_div_cancel_left₀ _ h.visc.ne']
  rfl

theorem potential_rate (ht : A₀.H.regular t) (hx : x ∈ openLevels) :
    HasDerivAt (fun u => potential (A₀.shape u) x)
      (A₀.ε*(A₀.push t x-A₀.push t 0)) t := by
  have hd := ordinary_of_left (h.shape_rate t hx)
    ((h.shape_smooth_time ht hx).differentiableAt (by simp))
  refine (hd.div_const (B x)).congr_deriv ?_
  rw [push,push,show B 0 = 1 by norm_num [B],div_one]
  have hb := B_pos hx
  field_simp

theorem integrated (hl : l ≤ r) (hx : x ∈ levels)
    (hi : ∀ y ∈ levels, IntegrableOn (fun t => A₀.push t y) (Icc l r)) :
    A₀.change l r x = A₀.integral l r x - A₀.integral l r 0 := by
  have hm : MapsTo (fun u => (u,x)) (Icc l r) (Icc l r ×ˢ openLevels) :=
    fun _ hu => ⟨hu,levels_open hx⟩
  have hc : ContinuousOn (fun u => potential (A₀.shape u) x) (Icc l r) :=
    ((h.shape_cont _).comp (continuous_id'.prodMk continuous_const).continuousOn hm).div_const _
  have hu := h.fundamental (g := fun t => A₀.ε*(A₀.push t x-A₀.push t 0)) hl hc
    (fun _ _ ht => h.potential_rate ht (levels_open hx))
    (((hi x hx).sub (hi 0 zero_level)).const_mul A₀.ε)
  rw [integral_const_mul,integral_sub (hi x hx) (hi 0 zero_level)] at hu
  rw [change,← hu,mul_div_cancel_left₀ _ h.visc.ne']
  rfl

end Valid

end Sample

end Gauge

end PastFlow

end Attract

end PeriodicFronts
