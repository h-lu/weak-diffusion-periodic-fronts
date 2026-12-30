module
public import Solutions.PastLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sequences of physical solutions following translates on expanding time intervals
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

structure Family (d : ℝ) where
  Y : ℕ → ℝ → X d
  u : ℕ → ST
  a : ℕ → ℝ
  phase : ℕ → ℝ
  center : ℝ

namespace Family
variable {P : Family d}

def refN (n : ST) (s : ℝ) : ST := fun t => n (s+t)

def vectors (P : Family d) (Φ : ℝ → X d) (n : ST) (i : ℕ) :=
  secant (P.a i) (P.Y i) (translates Φ (P.phase i)) (P.u i) (refN n (P.phase i))

def linear (P : Family d) (Φ : ℝ → X d) (n : ST) := Vector.limit (P.vectors Φ n)

structure Valid (P : Family d) (ε η : ℝ) (Φ : ℝ → X d) : Prop where
  pos : ∀ i, 0 < P.a i
  small : Tendsto P.a horizon (𝓝 0)
  shift : Tendsto P.phase horizon (𝓝 P.center)
  near : ∀ t, ∃ C > (0:ℝ), ∀ᶠ i in horizon, ∀ r ∈ Icc (t-1) (t+1),
    Slice ε η (P.Y i) (P.u i) r ∧ dist (P.Y i r) (Φ (P.phase i + r)) ≤ C*P.a i

theorem Valid.law (hp : P.Valid ε η Φ) (t : ℝ) :
    ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝 t, Slice ε η (P.Y z.1) (P.u z.1) z.2 := by
  obtain ⟨C,_,hh⟩ := hp.near t
  filter_upwards [tendsto_fst.eventually hh,tendsto_snd.eventually
    (Icc_mem_nhds (show t-1<t by linarith) (show t<t+1 by linarith))] with z hz hy
  exact (hz _ hy).1

theorem Valid.control (hp : P.Valid ε η Φ)
    (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (hn : ClassicalDensity ε univ Φ n) : Controlled (P.vectors Φ n) := by
  obtain ⟨M,hm⟩ := hc.compact.exists_bound_of_continuousOn
    (((continuous_field d).comp (continuous_base d)).continuousOn)
  have hb (s : ℝ) : |electric Φ s| ≤ M := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,electric] using hm (Φ s) (mem_range_self s)
  intro t
  obtain ⟨C,hC,hh⟩ := hp.near t
  have ht := hp.small.const_mul C
  rw [mul_zero] at ht
  refine ⟨controlCost ε η (M+1) C,?_⟩
  filter_upwards [hh,ht.eventually_lt_const one_pos] with i hi hv
  have hz (s : ℝ) : Slice ε η (translates Φ (P.phase i)) (refN n (P.phase i)) s :=
    (slice_periodic hε hη hc.1 hn _).translate
  refine secant_control (fun _ hr => (hi _ hr).1) (fun s _ => hz s) (hp.pos i) hC
    (fun _ hr => (hi _ hr).2) ?_ (fun s _ => (hb _).trans (le_add_of_nonneg_right zero_le_one))
  intro s hs
  have hu : |electric (P.Y i) s-electric Φ (P.phase i+s)| ≤ 1 :=
    (field_part _ _).trans ((hi _ hs).2.trans hv.le)
  linarith only [abs_sub_abs_le_abs_sub (electric (P.Y i) s) (electric Φ (P.phase i+s)),
    hu,hb (P.phase i+s)]

end Family

end PastFlow

end Attract

end PeriodicFronts
