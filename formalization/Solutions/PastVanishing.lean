module
public import Solutions.PastTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A decaying ancient solution of homogeneous convection diffusion vanishes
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

variable {u₀ : ST}

theorem Homogeneous.edge (h : Homogeneous ε M u₀) (hε : 0 < ε) (hm : 0 ≤ M)
    (hu : Continuous (Function.uncurry u₀)) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : ∀ t : ℝ, t ≤ 0 → ∀ x, u₀ t x ≤ C)
    (hl : ∀ t : ℝ, t ≤ 0 → ∀ x, R ≤ |x| → u₀ t x ≤ L)
    (hb : b ≤ 0) (hx : |x| ≤ R) : u₀ b x ≤ L := by
  refine le_of_forall_pos_le_add ?_
  intro ρ hρ
  let k := (M+1)/ε
  have hk : 0 < k := by unfold k; positivity
  have hk' : M+1 = ε*k := (mul_div_cancel₀ _ hε.ne').symm
  let a := ρ/exp (k*R)
  have ha : 0 < a := by unfold a; positivity
  have ha' (z : ℝ) (hz : z ≤ R) : a*exp (k*z) ≤ ρ :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hk.le)) ha.le).trans
      (div_mul_cancel₀ _ (exp_pos _).ne').le
  let c := a*exp (k*(-R))*k/2
  have hp : 0 < a*exp (k*(-R))*k := by positivity
  have hv : 0 < c := half_pos hp
  let l := b-C/c
  have hs : l ≤ b := sub_le_self b (div_nonneg hC hv.le)
  have he : c*(l-b) = -C := by
    rw [show l-b = -(C/c) by unfold l; ring,mul_neg,mul_div_cancel₀ _ hv.ne']
  have hw : u₀ b x ≤ tilt u₀ k b a c b x := by
    rw [tilt,sub_self,mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine hw.trans (box_upper hε (tilt_cont hu _ _ _ _) hs ((abs_nonneg _).trans hx) ?_ ?_ ?_ hx)
  · intro z hz
    rw [tilt,he]
    linarith only [hc _ (hs.trans hb) z,ha' z hz.2,hL]
  · intro t ht z hz hz'
    rw [tilt]
    exact (add_le_add (add_le_add (hl t (ht.2.trans hb) z hz') (ha' z hz.2))
      (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr ht.2))).trans (add_zero _).le
  intro t ht z hz
  exact h.strict hk hk' ha (half_lt_self hp) (ht.2.trans hb) hz.1.le

theorem Homogeneous.nonpos (h : Homogeneous ε M u₀) (hε : 0 < ε) (hm : 0 ≤ M)
    (hu : Continuous (Function.uncurry u₀)) (hC : 0 ≤ C) (hν : 0 < ν)
    (hc : ∀ t : ℝ, t ≤ 0 → ∀ x, u₀ t x ≤ C*exp (-(ν*|x|)))
    (ht : t ≤ 0) (x : ℝ) : u₀ t x ≤ 0 := by
  have hs : Tendsto (fun r : ℝ => -(ν*r)) atTop atBot := by
    simpa only [neg_mul] using! (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hν)
  have hl := (tendsto_exp_atBot.comp hs).const_mul C
  rw [mul_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop |x|] with R hR
  refine h.edge hε hm hu hC (by exact mul_nonneg hC (exp_pos _).le) ?_ ?_ ht hR
  · intro s h z
    exact (hc s h z).trans (mul_le_of_le_one_right hC
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hν.le (abs_nonneg _)))))
  intro s h z hz
  exact (hc s h z).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hν.le))) hC)

theorem Homogeneous.vanish (h : Homogeneous ε M u₀) (hε : 0 < ε) (hm : 0 ≤ M)
    (hu : Continuous (Function.uncurry u₀)) (hC : 0 ≤ C) (hν : 0 < ν)
    (hc : ∀ t : ℝ, t ≤ 0 → ∀ x, |u₀ t x| ≤ C*exp (-(ν*|x|)))
    (ht : t ≤ 0) (x : ℝ) : u₀ t x = 0 := by
  refine le_antisymm (h.nonpos hε hm hu hC hν
    (fun s hs z => (le_abs_self _).trans (hc s hs z)) ht x) (neg_nonpos.mp ?_)
  exact h.neg.nonpos hε hm hu.neg hC hν
    (fun s hs z => (neg_le_abs _).trans (hc s hs z)) ht x

end PastFlow

end Attract

end PeriodicFronts
