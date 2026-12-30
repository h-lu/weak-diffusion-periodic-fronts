module
public import Solutions.PassLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving crossing evaluation with the first stretched derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

theorem abs_rate {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v : ℝ, HasDerivAt f v t ∧ |v| ≤ K) :
    |f b-f a| ≤ K*(b-a) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  refine abs_le.mpr ⟨?_,rate_upper hab hc (fun t ht =>
    ⟨_,(hd t ht).choose_spec.1,(abs_le.mp (hd t ht).choose_spec.2).2⟩)⟩
  rw [← neg_mul]
  exact rate_lower hab hc (fun t ht => ⟨_,(hd t ht).choose_spec.1,
    (abs_le.mp (hd t ht).choose_spec.2).1⟩)

theorem inv_gap (hk : 0 < k) (hx : k ≤ x) (hy : k ≤ y) :
    |1/x-1/y| ≤ |x-y|/k^2 := by
  have h₁ := hk.trans_le hx
  have h₂ := hk.trans_le hy
  rw [show 1/x-1/y = (y-x)/(x*y) by field_simp,abs_div,abs_sub_comm y,
    abs_of_pos (mul_pos h₁ h₂)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hk)
    (by rw [sq]; exact mul_le_mul hx hy hk.le h₁.le)

theorem B_gap (hx : x ∈ levels) (hy : y ∈ levels) :
    |B x-B y| ≤ 2*|x-y| := by
  rw [show B x - B y = (x+y)*(y-x) by unfold B; ring,abs_mul,abs_sub_comm y,
    abs_of_nonneg (add_nonneg hx.1 hy.1)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx.2,hy.2]) (abs_nonneg _)

namespace View
variable (a : View d k K g s r z)
include a

theorem slope_grad (hx : x ∈ levels) (hb : k ≤ B x) :
    |deriv g x| ≤ 3*K/k^2 := by
  have ho := levels_open hx
  have hk := a.data.pos
  have he : B x ^ 2 * deriv g x =
      Mix.dx (Mix.density g) x + 2*x*(B x*g x) := by
    unfold Mix.density
    rw [Mix.dx,Mix.product_first a.reg.smooth ho,Mix.dx]
    ring
  rw [le_div_iff₀ (sq_pos_of_pos hk),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hb 2)
    (abs_nonneg (deriv g x))).trans
  rw [← abs_of_nonneg (sq_nonneg (B x)),← abs_mul,he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*x by linarith only [hx.1])]
  have hu := mul_le_mul (show 2*x ≤ 2 by linarith only [hx.2])
    (density_le a.data hx) (abs_nonneg _) (by norm_num)
  linarith only [hu,a.grad _ ho]

theorem slope_mono_gap (hx : x ∈ levels) (hy : y ∈ levels) (hb : k ≤ B y) (hxy : x ≤ y) :
    |g y-g x| ≤ 3*K/k^2*(y-x) := by
  have hi := level_between hx hy
  apply abs_rate hxy (a.reg.smooth.continuousOn.mono (fun _ hv => levels_open (hi hv)))
  intro v hv
  have hv' := hi (Ioo_subset_Icc_self hv)
  exact ⟨_,Mix.diff a.reg.smooth (levels_open hv'),
    a.slope_grad hv' (hb.trans (B_anti hv' hy hv.2.le))⟩

theorem slope_gap (hw : w ∈ levels) (hb : k ≤ B w) : |g z-g w| ≤ 3*K/k^2*|z-w| := by
  rcases le_total w z with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact a.slope_mono_gap hw a.data.level a.data.cut he
  rw [abs_sub_comm,abs_sub_comm z,abs_of_nonneg (sub_nonneg.mpr he)]
  exact a.slope_mono_gap a.data.level hw hb he

theorem inverse (b' : View d k K f t u w) (hm : levelSize weight (fun x => g x-f x) ≤ M) :
    |1/(g z+r)-1/(f w+u)| ≤
      (3*K/k^2*|z-w| + 2*M*(1/k)/k + |r-u|)/k^2 := by
  have hk := a.data.pos
  apply (inv_gap hk (a.data.lower a.data.level) (b'.data.lower b'.data.level)).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg k)
  rw [show g z+r-(f w+u) = g z-g w+(g w-f w)+(r-u) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (a.slope_gap b'.data.level b'.data.cut)
      (a.local_bound b' hm b'.data.level b'.data.cut).1)) le_rfl)

end View

end Passage

end PeriodicFronts
