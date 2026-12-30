module
public import Solutions.CurveSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The actual short-time response to an electric impulse
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {Q P : ℝ → Ambient} {M A r : ℝ}

def modulus (ε η M t : ℝ) :=
  heatCost ε*(2*√t)*(7*M) + t*(η⁻¹*(7+30*(M+1)^2))

theorem loss_integral (ht : 0 ≤ t) (ε η M : ℝ) :
    (∫ s in Ioo 0 t, lossKernel ε η M s) = modulus ε η M t := by
  have h := root_int ht (heatCost ε)
  unfold lossKernel modulus
  rw [integral_add (h.1.integrable.mul_const _)
    (integrableOn_const measure_Ioo_lt_top.ne).integrable,integral_mul_const,h.2,
    setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left ht,smul_eq_mul]

theorem modulus_cont (ε η M : ℝ) : Continuous (modulus ε η M) := by
  unfold modulus
  fun_prop

@[simp] theorem modulus_zero (ε η M : ℝ) : modulus ε η M 0 = 0 := by
  simp [modulus]

theorem advance_same (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hP : ContinuousOn P (Icc 0 t))
    (hq : ∀ r ∈ Icc 0 t, ‖Q r‖ ≤ M) (hp : ∀ r ∈ Icc 0 t, ‖P r‖ ≤ M)
    (ha : ∀ r ∈ Icc 0 t, dist (Q r) (P r) ≤ A) (q : Ambient) :
    dist (advance ε η q Q t) (advance ε η q P t) ≤ modulus ε η M t * A := by
  have he := advance_prebound hε hη ht hQ hP q q
  rw [dist_self,zero_add] at he
  have h₁ := (heatForcing_integrable hε ht hQ).integrable.sub (heatForcing_integrable hε ht hP)
  have h₂ := (drive_int hQ).integrable.sub (drive_int hP)
  rw [← loss_integral ht,← reverse_time ht,← integral_mul_const]
  refine he.trans (integral_mono_ae (h₁.norm.add (h₂.abs.const_mul η⁻¹))
    ((reverse_time_int ht (lossKernel_int ε η M ht)).integrable.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs' := Ioo_subset_Icc_self hs
  have hm := (norm_nonneg _).trans (hq s hs')
  change ‖heatForcing ε (t-s) (Q s) - heatForcing ε (t-s) (P s)‖ +
      η⁻¹*|drive (Q s)-drive (P s)| ≤ lossKernel ε η M (t-s)*A
  rw [← dist_eq_norm,lossKernel,add_mul,mul_assoc _ (7*M),mul_assoc η⁻¹]
  refine add_le_add ((heatForcing_dist hε (sub_pos.mpr hs.2) _ _).trans ?_)
    (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hη).le)
  · have := heatCost_pos hε
    exact mul_le_mul_of_nonneg_left ((advect_lip (hq s hs') (hp s hs')).trans
      (mul_le_mul_of_nonneg_left (ha s hs') (by positivity))) (by positivity)
  exact (drive_lip (hq s hs') (hp s hs')).trans
    (mul_le_mul_of_nonneg_left (ha s hs') (by positivity))

theorem advance_pure (ε η : ℝ) (q : Ambient) (Q : ℝ → Ambient) (t r : ℝ) :
    advance ε η (q+r • pure) Q t = advance ε η q Q t + r • pure := by
  apply WithLp.ofLp_injective 1
  refine Prod.ext ?_ ?_
  · simp [advance,freeL,initialL,pure]
  · change (q.snd+r*1) + _ = (q.snd + _) + r*1
    exact add_right_comm _ _ _

theorem pure_norm : ‖pure‖ = 1 := by simp [ambient_norm,pure]

theorem short_bound (hε : 0 < ε) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ C : ℝ → ℝ, Continuous C ∧ C 0 = 0 ∧
      ∀ q : Ambient, ‖q‖ ≤ M → ∀ r : ℝ, |r| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1,
        ‖ambientFlow hε hη (q+r • pure) t - ambientFlow hε hη q t - r • pure‖ ≤ C t * |r| := by
  have hm : 0 ≤ M+1 := by positivity
  obtain ⟨K,_,hk⟩ := segment_bound hε hη zero_le_one hm
  obtain ⟨C,_,hc⟩ := segment_uniform_lip hε hη zero_le_one hm
  refine ⟨fun t => modulus ε η K t*C,(modulus_cont _ _ _).mul continuous_const,
    by simp,fun q hq r hr t ht => ?_⟩
  have hi : ‖r • pure‖ = |r| := by rw [norm_smul,pure_norm,mul_one,Real.norm_eq_abs]
  have hp : ‖q+r • pure‖ ≤ M+1 := (norm_add_le _ _).trans (add_le_add hq (hi.trans_le hr))
  have hq' : ‖q‖ ≤ M+1 := hq.trans (le_add_of_nonneg_right zero_le_one)
  have hs (p : Ambient) := ambientFlow_segment hε hη p zero_le_one
  have hb (p : Ambient) (hb : ‖p‖ ≤ M+1) (s : ℝ) (hu : s ∈ Icc (0:ℝ) t) :
      ‖ambientFlow hε hη p s‖ ≤ K :=
    (hk p hb s ⟨hu.1,hu.2.trans ht.2⟩ _ (ambientFlow_segment hε hη p hu.1)).le
  rw [(hs _).2 ht,(hs q).2 ht,advance_pure,add_sub_right_comm,add_sub_cancel_right,
    ← dist_eq_norm,mul_assoc]
  refine advance_same hε hη ht.1 (ambientFlow_segment hε hη _ ht.1).1
    (ambientFlow_segment hε hη _ ht.1).1 (hb _ hp) (hb _ hq') ?_ q
  intro s hu
  have he := hc _ _ _ _ (hs _) (hs _) hp hq' s ⟨hu.1,hu.2.trans ht.2⟩
  rwa [show dist (q+r • pure) q = |r| by
    rw [dist_eq_norm,add_sub_cancel_left,hi]] at he

end FieldCone
end PeriodicFronts
