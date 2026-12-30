module
public import Solutions.PastIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous convergence of the linearized current in both variables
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

namespace Family
variable {P : Family d}

def currentLimit (P : Family d) (Φ : ℝ → X d) (n : ST) :=
  (P.linear Φ n).transport (electric (translates Φ P.center)) (refN n P.center) (refN n P.center)

theorem first_joint (h : Controlled (P.vectors Φ n)) :
    Joint (fun i => Function.uncurry (P.vectors Φ n i).h) (Function.uncurry (P.linear Φ n).h) :=
  fun z => h.first_along tendsto_fst ((continuous_fst.tendsto z).comp tendsto_snd)
    ((continuous_snd.tendsto z).comp tendsto_snd)

theorem Valid.current_joint (hp : P.Valid ε η Φ) (hc : RegularPeriodic ε η Φ)
    (hn : Continuous (Function.uncurry n)) (h : Controlled (P.vectors Φ n)) :
    Joint (fun i => Function.uncurry (P.currents Φ n i))
      (Function.uncurry (P.currentLimit Φ n)) := by
  intro z
  let l := horizon ×ˢ 𝓝 z
  have hi : Tendsto Prod.fst l horizon := tendsto_fst
  have ht : Tendsto (fun w : ℕ × ℝ × ℝ => w.2.1) l (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp tendsto_snd
  have hx : Tendsto (fun w : ℕ × ℝ × ℝ => w.2.2) l (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp tendsto_snd
  have hm := (hn.tendsto (P.center+z.1,z.2)).comp
    (((hp.shift.comp hi).add ht).prodMk_nhds hx)
  have hu : Tendsto (fun w : ℕ × ℝ × ℝ => P.u w.1 w.2.1 w.2.2) l
      (𝓝 (n (P.center+z.1) z.2)) := by
    have hr := (((hp.small.comp hi).mul (h.first_along hi ht hx)).div_const 4).add hm
    rw [zero_mul,zero_div,zero_add] at hr
    refine hr.congr fun w => ?_
    change P.a w.1 * (4*(P.u w.1 w.2.1 w.2.2-n (P.phase w.1+w.2.1) w.2.2)/P.a w.1)/4 +
      n (P.phase w.1+w.2.1) w.2.2 = _
    rw [mul_div_cancel₀ _ (hp.pos _).ne']
    ring
  have he := (hp.charges hc.1 h z.1).comp (hi.prodMk ht)
  exact (((he.const_mul 7).mul ((tendsto_const_nhds.sub hu).sub hm)).mul
    (h.first_along hi ht hx)).add (((h.field_along hi ht).const_mul 28).mul
      (hm.mul (tendsto_const_nhds.sub hm)))

end Family

end PastFlow

end Attract

end PeriodicFronts
