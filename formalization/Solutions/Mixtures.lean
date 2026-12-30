module
public import Solutions.PeriodicRanges
public import Checks.Variations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex mixtures on the actual constrained Sobolev slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d a : ℝ}

theorem WeakDx.sub {u v p q : L2} (hu : WeakDx u v) (hp : WeakDx p q) :
    WeakDx (u-p) (v-q) := by
  simpa only [neg_one_smul,neg_add_eq_sub] using weak_affine hu hp (-1)

theorem physical_mixture (x y : D d) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ z : D d, field z = field x ∧
      density z =ᵐ[volume] fun w => (1-a)*density x w + a*density y w := by
  let n := fun w => (1-a)*density x w + a*density y w
  have hn : (fun w => n w - step w) =
      fun w => (1-a)*(density x w-step w) + a*(density y w-step w) := by
    funext w
    unfold n
    ring
  have hx := (excess_integrable x).const_mul (1-a)
  have hy := (excess_integrable y).const_mul a
  have hr : ∀ᵐ w, n w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [data_range x,data_range y] with w hw hw'
    have hp := sub_nonneg.mpr ha.2
    exact ⟨add_nonneg (mul_nonneg hp hw.1) (mul_nonneg ha.1 hw'.1),
      (add_le_add (mul_le_of_le_one_right hp hw.2)
        (mul_le_of_le_one_right ha.1 hw'.2)).trans (by simp)⟩
  have hm : (∫ w, n w - step w) = -d := by
    rw [hn,integral_add hx hy,integral_const_mul,integral_const_mul,signed_mass,signed_mass]
    ring
  obtain ⟨z,hz,he⟩ := (data_iff n (field x) (d := d)).mpr ⟨hr,by rw [hn]; exact hx.add hy,hm⟩
  exact ⟨z,he,hz⟩

theorem regular_mixture (x y : X d) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ z : X d, field (base z) = field (base x) ∧
      density (base z) =ᵐ[volume] (fun w => (1-a)*density (base x) w + a*density (base y) w) ∧
      jet z = a • (jet y - jet x) + jet x := by
  obtain ⟨q,he,hq⟩ := physical_mixture (base x) (base y) ha
  let J := a • (jet y - jet x) + jet x
  have hx : SobolevGraph (base x) (jet x) := x.property
  have hy : SobolevGraph (base y) (jet y) := y.property
  have hj : SobolevGraph q J := by
    refine ⟨?_,weak_affine hx.2.1 (hy.2.1.sub hx.2.1) a,
      weak_affine hx.2.2 (hy.2.2.sub hx.2.2) a⟩
    filter_upwards [Lp.coeFn_add (a • ((jet y).fst - (jet x).fst)) (jet x).fst,
      Lp.coeFn_smul a ((jet y).fst - (jet x).fst),Lp.coeFn_sub (jet y).fst (jet x).fst,
      hx.1,hy.1,hq] with z hz h₁ h₂ h₃ h₄ h₅
    change (a • ((jet y).fst - (jet x).fst) + (jet x).fst) z = _
    rw [hz,Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.sub_apply,h₃,h₄,h₅]
    ring
  exact ⟨⟨WithLp.toLp 1 (q,J),hj⟩,he,hq,rfl⟩

theorem mixture_observation {x y z : D d}
    (hn : density z =ᵐ[volume] fun w => (1-a)*density x w + a*density y w) :
    observe z = (1-a)*observe x + a*observe y := by
  rw [observe, integral_congr_ae (ae_restrict_of_ae hn),
    integral_add ((observe_integrable x).const_mul _) ((observe_integrable y).const_mul _),
    integral_const_mul,integral_const_mul,observe,observe]
  ring

theorem mixture_hDist {x y z : X d} (ha : 0 ≤ a)
    (he : field (base z) = field (base x)) (hj : jet z = a • (jet y - jet x) + jet x) :
    hDist z x = a * dist (jet y) (jet x) := by
  rw [hDist,he,hj,dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
    sub_self,abs_zero,add_zero,dist_eq_norm]

end PeriodicFronts
