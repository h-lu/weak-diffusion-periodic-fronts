module
public import Solutions.PastFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The full limiting equation for a family approaching one periodic orbit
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

theorem Valid.ref_charge (hp : P.Valid ε η Φ) (hc : ClassicalOn ε η univ Φ) :
    Joint (fun i => electric (translates Φ (P.phase i))) (electric (translates Φ P.center)) :=
  fun _ => (hc.field_cont.tendsto _).comp ((hp.shift.comp tendsto_fst).add tendsto_snd)

theorem Valid.ref_density (hp : P.Valid ε η Φ) (hn : Continuous (Function.uncurry n)) (x : ℝ) :
    Joint (fun i t => refN n (P.phase i) t x) (fun t => refN n P.center t x) :=
  fun t => (hn.tendsto (P.center+t,x)).comp
    (((hp.shift.comp tendsto_fst).add tendsto_snd).prodMk_nhds tendsto_const_nhds)

theorem Valid.charges (hp : P.Valid ε η Φ) (hc : ClassicalOn ε η univ Φ)
    (h : Controlled (P.vectors Φ n)) :
    Joint (fun i => electric (P.Y i)) (electric (translates Φ P.center)) := by
  intro t
  have hs : Tendsto Prod.snd (horizon ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have hh := ((hp.small.comp tendsto_fst).mul (h.field_along tendsto_fst hs)).add
    (hp.ref_charge hc t)
  rw [zero_mul,zero_add] at hh
  apply hh.congr
  intro z
  change P.a z.1 * ((electric (P.Y z.1) z.2 - electric (translates Φ (P.phase z.1)) z.2)
    / P.a z.1) + _ = _
  rw [mul_div_cancel₀ _ (hp.pos z.1).ne']
  exact sub_add_cancel _ _

theorem Valid.densities (hp : P.Valid ε η Φ) (hn : Continuous (Function.uncurry n))
    (h : Controlled (P.vectors Φ n)) (x : ℝ) :
    Joint (fun i t => P.u i t x) (fun t => refN n P.center t x) := by
  intro t
  have hs : Tendsto Prod.snd (horizon ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have hh := (((hp.small.comp tendsto_fst).mul
    (h.first_along tendsto_fst hs (tendsto_const_nhds (x := x)))).div_const 4).add
      (hp.ref_density hn x t)
  rw [zero_mul,zero_div,zero_add] at hh
  apply hh.congr
  intro z
  change P.a z.1 * (4*(P.u z.1 z.2 x - refN n (P.phase z.1) z.2 x) / P.a z.1) / 4 +
    refN n (P.phase z.1) z.2 x = P.u z.1 z.2 x
  rw [mul_div_cancel₀ _ (hp.pos z.1).ne']
  ring

theorem Valid.system (hp : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hs : Continuous (Function.uncurry n)) :
    (P.linear Φ n).Linear ε η (electric (translates Φ P.center)) (refN n P.center) := by
  have h := hp.control hε hη hc hn
  refine h.linear (hp.charges hc.1 h) (hp.ref_charge hc.1)
    (N₁ := P.u) (N₂ := fun i => refN n (P.phase i))
    (hp.densities hs h) (hp.ref_density hs) ?_
  intro t
  filter_upwards [hp.law t] with z hz
  exact secant_law hz (Slice.translate (s := P.phase z.1)
    (slice_periodic hε hη hc.1 hn _)) _

end Family

end PastFlow

end Attract

end PeriodicFronts
