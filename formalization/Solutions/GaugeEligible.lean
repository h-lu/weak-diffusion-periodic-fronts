module
public import Solutions.GaugeSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Preservation of the spatial regularity hypotheses under centering and rescaling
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


def stripped (P : Mode) : Mode := ⟨P.e,fun t => strip (P.G t)⟩

theorem strip_regular (h : P.Regular) : (stripped P).Regular := by
  refine ⟨h.field,?_⟩
  intro t y hy
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => P.G z.1 0) (t,y) :=
    (h.mass t (levels_open zero_level)).comp (t,y) (f := fun z : ℝ × ℝ => (z.1,0))
      (g := Function.uncurry P.G) (contDiffAt_fst.prodMk contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B z.2) (t,y) :=
    contDiffAt_const.sub (contDiffAt_snd.pow 2)
  exact (h.mass t hy).sub (hv.mul hb)

theorem scale_motion (hm : Zoom.Motion ε L Q n t) (ha : 0 < a) :
    Zoom.Motion ε (a*L) Q (fun t x => a*n t x) t := by
  obtain ⟨hs,b,c,e,hb,hc,he,hd⟩ := hm
  have h (z) (hz : |z| ≤ L) : |a*z| ≤ a*L := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hz ha.le
  refine ⟨contDiffOn_const.mul hs,a*b,a*c,a*e,h b hb,h c hc,h e he,fun x hx => ?_⟩
  refine ((hd x hx).const_mul a).congr_deriv ?_
  rw [second_scale hs a hx]
  ring

namespace Sample
variable {A₀ : Sample d}

theorem Valid.eligible (h : A₀.Valid W k K) (a α : ℝ) :
    Zoom.Eligible α (fun t x => a*A₀.shape t x) A₀.clock := by
  have hp := Zoom.warp_smooth (strip_regular h.raw.toRegular) α
  have hj := Zoom.warp_smooth (strip_regular (h.law A₀.s).toRegular) α
  refine ⟨⟨fun t x => a * Zoom.warp α ((stripped A₀.raw).G t) x,
    fun t x => a * Zoom.warp α ((stripped (neutral A₀.H A₀.ε)).G t) x,
      contDiff_const.mul hp,contDiff_const.mul hj,fun t x => ?_⟩,h.toTrack.continuous⟩
  simp only [Zoom.warp,shape,stripped,strip,variation,matched,Mode.change]
  ring

end Sample


end Gauge

end PastFlow

end Attract

end PeriodicFronts
