module
public import Solutions.PastHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smallness of the trace and of the freely evolved graph errors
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

theorem Valid.small_base (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hh : (P.linear Φ n).h t = 0) (he : (P.linear Φ n).e t = 0)
    (hν : 0 < ν) (ht : P.TightAt Φ ν t) (hD : 0 < D) :
    ∀ᶠ i in horizon, dist (base (P.Y i t)) (base (Φ (P.phase i+t))) ≤ D*P.a i := by
  have hu := (h.control hε hη hc hn).field t
  change Tendsto _ _ (𝓝 ((P.linear Φ n).e t)) at hu
  rw [he] at hu
  filter_upwards [h.l1 hε hη hc hn hh hν ht (half_pos hD),
    hu.abs.eventually_le_const (by rw [abs_zero]; exact half_pos hD : |(0:ℝ)| < D/2)] with i hi hv
  change |(field (base (P.Y i t)) - field (base (Φ (P.phase i + t)))) / P.a i| ≤ _ at hv
  rw [abs_div,abs_of_pos (h.pos i),div_le_iff₀ (h.pos i)] at hv
  rw [dist_data]
  exact (add_le_add hi hv).trans (le_of_eq (by ring))

theorem Valid.small_heat (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hh : (P.linear Φ n).h t = 0) (hν : 0 < ν) (ht : P.TightAt Φ ν t)
    (hτ : 0 < τ) :
    ∀ᶠ i in horizon, Orders (sweep (kernel ε τ)
      (deltaN (P.Y i t) (Φ (P.phase i+t)))) (P.a i/12) := by
  obtain ⟨C,hC,hu⟩ := h.near t
  obtain ⟨D,hD,_,hd⟩ := short_sqrt (6*heatGain ε τ*√(2*C)) one_pos
  have he : heatGain ε τ*√(2*C*D) ≤ 1/12 := by
    rw [sqrt_mul (by positivity : 0 ≤ 2*C)]
    linarith only [hd]
  filter_upwards [h.l1 hε hη hc hn hh hν ht hD,hu] with i hi hv
  obtain ⟨hy,hl⟩ := hv t ⟨by linarith,by linarith⟩
  have hz := slice_periodic hε hη hc.1 hn (P.phase i+t)
  have hj := (JetBounds.of_states hy.smooth hz.smooth hy.ae hz.ae).weaken hl
  refine (heat_from_mass hε hτ (h.pos i) hj (hy.ae.sub hz.ae) hi).weaken ?_
  exact (mul_le_mul_of_nonneg_right he (h.pos i).le).trans (le_of_eq (by ring))

end Family

end PastFlow

end Attract

end PeriodicFronts
