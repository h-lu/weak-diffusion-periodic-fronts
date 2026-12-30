module
public import Solutions.PastTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One uniform bound for all space on a compact time interval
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

theorem uniform_strip {P : ℝ → ℕ → ℝ → Prop}
    (hm : ∀ {a b}, a ≤ b → ∀ i t, P a i t → P b i t)
    (hp : ∀ t, ∃ C, ∀ᶠ z : ℕ × ℝ in horizon ×ˢ 𝓝 t, P C z.1 z.2)
    (a b : ℝ) : ∃ C > (0:ℝ), ∀ᶠ i in horizon, ∀ r ∈ Icc a b, P C i r := by
  have hu : ∀ᶠ z : (ℝ × ℕ) × ℝ in (atTop ×ˢ horizon) ×ˢ 𝓝ˢ (Icc a b),
      P z.1.1 z.1.2 z.2 := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t _
    obtain ⟨C,hc⟩ := hp t
    obtain ⟨_,hi,_,hr,h⟩ := eventually_prod_iff.mp hc
    filter_upwards [tendsto_fst.eventually (tendsto_fst.eventually (eventually_ge_atTop C)),
      tendsto_fst.eventually (tendsto_snd.eventually hi),tendsto_snd.eventually hr] with z hz hv hw
    exact hm hz _ _ (h hv hw)
  exact ((eventually_gt_atTop 0).and
    (hu.curry.mono fun _ hz => hz.self_of_nhdsSet).curry).exists

variable {A : Vector}

theorem Vector.transport_le (h : A.Size C t) (he : |f t| ≤ M)
    (hn : n t x ∈ Icc 0 1) (hm : m₀ t x ∈ Icc 0 1) :
    |A.transport f n m₀ t x| ≤ 7*M*C+28*C := by
  have hc := (abs_nonneg _).trans h.field
  have hM := (abs_nonneg _).trans he
  have hu : |1-n t x-m₀ t x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hn.2,hm.2],by linarith only [hn.1,hm.1]⟩
  have hv : |m₀ t x*(1-m₀ t x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]
    exact (mul_le_of_le_one_right hm.1 (sub_le_self _ hm.1)).trans hm.2
  rw [Vector.transport,F]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hu).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))) (h.first x) (abs_nonneg _) (by positivity)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<28)]
  exact (mul_le_of_le_one_right (by positivity) hv).trans
    (mul_le_mul_of_nonneg_left h.field (by norm_num))

end PastFlow

end Attract

end PeriodicFronts
