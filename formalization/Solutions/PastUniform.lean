module
public import Solutions.PastAdjust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform smallness of the density difference on each bounded interval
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

theorem Valid.uniform_first (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hh : (P.linear Φ n).h t = 0) {S : Set ℝ} (hs : IsCompact S) (hδ : 0 < δ) :
    ∀ᶠ i in horizon, ∀ x ∈ S, |(P.vectors Φ n i).h t x| ≤ δ := by
  have ha : ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝ˢ S, |(P.vectors Φ n z.1).h t z.2| ≤ δ := by
    apply hs.mem_prod_nhdsSet_of_forall
    intro x _
    have hx := (h.control hε hη hc hn).first_along
      (tendsto_fst (f := horizon) (g := 𝓝 x)) (tendsto_const_nhds (x := t)) tendsto_snd
    change Tendsto _ _ (𝓝 ((P.linear Φ n).h t x)) at hx
    rw [hh,Pi.zero_apply] at hx
    exact (hx.abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < δ))
  exact ha.curry.mono fun _ hi => hi.self_of_nhdsSet

theorem Valid.slice_at (h : P.Valid ε η Φ) (t : ℝ) :
    ∀ᶠ i in horizon, Slice ε η (P.Y i) (P.u i) t := by
  obtain ⟨_,_,hh⟩ := h.near t
  exact hh.mono fun _ hi => (hi t ⟨by linarith,by linarith⟩).1

theorem Valid.uniform_density (h : P.Valid ε η Φ) (hε : 0 < ε) (hη : 0 < η)
    (hc : RegularPeriodic ε η Φ) (hn : ClassicalDensity ε univ Φ n)
    (hh : (P.linear Φ n).h t = 0) {S : Set ℝ} (hs : IsCompact S) (hδ : 0 < δ) :
    ∀ᶠ i in horizon, ∀ᵐ x, x ∈ S →
      |deltaN (P.Y i t) (Φ (P.phase i+t)) x| ≤ δ * P.a i := by
  filter_upwards [h.uniform_first hε hη hc hn hh hs hδ,h.slice_at t] with i hi hu
  filter_upwards [hu.ae,(slice_periodic hε hη hc.1 hn (P.phase i+t)).ae] with x hx hy
  intro hS
  have he : |4*(P.u i t x-n (P.phase i+t) x)/P.a i| ≤ δ := hi x hS
  rw [hx,hy,abs_div,abs_of_pos (h.pos i),div_le_iff₀ (h.pos i),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans he

end Family

end PastFlow

end Attract

end PeriodicFronts
