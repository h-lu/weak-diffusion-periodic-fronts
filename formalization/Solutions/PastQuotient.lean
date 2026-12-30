module
public import Solutions.PastCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering derivative convergence from a common spatial modulus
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

variable {α : Type*} {l₀ : Filter α} {f₀ g₀ : α → ℝ → ℝ} {w₀ : ℝ → ℝ}

theorem conv_near {F G H : α → ℝ} (hg : Tendsto G l₀ (𝓝 a)) (hh : Tendsto H l₀ (𝓝 0))
    (he : ∀ᶠ i in l₀, |F i-G i| ≤ H i) : Tendsto F l₀ (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [he] with i hi
  rw [dist_comm,Real.dist_eq]
  exact hi

theorem slope_from_modulus (hd : ∀ x, HasDerivAt f (g x) x)
    (hw : MonotoneOn w₀ (Ici (0:ℝ))) (hb : ∀ x y, |g x-g y| ≤ w₀ |x-y|)
    (hx : 0 < a) (x : ℝ) : |g x| ≤ w₀ a + |(f (x+a)-f x)/a| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right x hx)
    hc.continuousOn (fun z _ => hd z)
  rw [add_sub_cancel_left] at he
  have hu := hw (show |x-y| ∈ Ici (0:ℝ) from abs_nonneg _) (show a ∈ Ici (0:ℝ) from hx.le)
    (show |x-y| ≤ a by rw [abs_of_neg (sub_neg.mpr hy.1)]; linarith only [hy.2])
  rw [← he]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ((hb x y).trans hu))

theorem derivative_zero (hd : ∀ᶠ i in l₀, ∀ x, HasDerivAt (f₀ i) (g₀ i x) x)
    (hw : MonotoneOn w₀ (Ici (0:ℝ))) (hc : Tendsto w₀ (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ i in l₀, ∀ x y, |g₀ i x-g₀ i y| ≤ w₀ |x-y|)
    (hf : ∀ x, Tendsto (fun i => f₀ i x) l₀ (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => g₀ i x) l₀ (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
    (hc.eventually_lt_const (half_pos hδ))).exists
  have hl := (((hf (x+a)).sub (hf x)).div_const a).abs
  rw [sub_self,zero_div,abs_zero] at hl
  filter_upwards [hd,hb,hl.eventually_lt_const (half_pos hδ)] with i hi hj hk
  rw [Real.dist_eq,sub_zero]
  exact (slope_from_modulus hi hw hj ha x).trans_lt (by linarith only [ha',hk])

theorem sub_modulus {u v : ℝ → ℝ} (hu : ∀ x y, |u x-u y| ≤ w₀ |x-y|)
    (hv : ∀ x y, |v x-v y| ≤ w₀ |x-y|) (x y : ℝ) :
    |(u x-v x)-(u y-v y)| ≤ 2*w₀ |x-y| := by
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu _ _) (hv _ _))

end PastFlow

end Attract

end PeriodicFronts
