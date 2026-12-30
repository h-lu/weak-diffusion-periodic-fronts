module
public import Solutions.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whole-line primitive and observation comparison for distinct fields
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε a b s t K : ℝ} {Y Z : ℝ → D d} {u v : ST}

namespace HasProfile

theorem primitive_estimate (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hε : 0 < ε) (hs : 0 < s) (hK : 0 ≤ K)
    (hk : ∀ r ∈ Icc s b, |field (Y r) - field (Z r)| ≤ K) :
    ∀ t ∈ Icc s b, ∀ x, |primitive ε s Y u t x - primitive ε s Z v t x| ≤
      dist (Y s) (Z s) + 7*K*(t-s) := by
  obtain ⟨M,hM,hm⟩ := coefficient_bdd hu.coeff_cont hs b
  obtain ⟨C,hC⟩ := hu.primitive_diff_bound hv hs b
  refine parabolic_abs_le (u := fun t x => primitive ε s Y u t x - primitive ε s Z v t x)
    hε hM dist_nonneg (by positivity)
    ((hu.primitive_cont hs).sub (hv.primitive_cont hs)) hC ?_ ?_
  · intro x
    simp only [primitive,anchorFlux,intervalIntegral.integral_same,add_zero]
    exact anchored_dist (hu.profile.space hs) (hv.profile.space hs)
      (hu.version _ hs) (hv.version _ hs) _
  intro t ht x
  let B := coeff Y t * (1-u t x-v t x)
  have ht' := hs.trans ht.1
  have h₁ := hu.range t ht' x
  have h₂ := hv.range t ht' x
  refine ⟨_,_,_,B,(hu.primitive_contact hs ht.1 x).sub (hv.primitive_contact hs ht.1 x),?_,?_⟩
  · rw [show B = coeff Y t * (1-u t x-v t x) from rfl,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hm t (Ioc_subset_Icc_self ht))
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  suffices h : |7 * (field (Y t) - field (Z t)) * (v t x * (1-v t x))| ≤ 7*K by
    convert h using 2
    unfold B boundaryFlux flux coeff F
    ring
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 7)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (hk _ (Ioc_subset_Icc_self ht)) (by norm_num))
  rw [abs_of_nonneg (mul_nonneg h₂.1 (sub_nonneg.mpr h₂.2))]
  linarith [h₂.2,sq_nonneg (v t x)]

theorem anchored_estimate (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hε : 0 < ε) (ha : 0 ≤ a) (ht : a < t) (hK : 0 ≤ K)
    (hk : ∀ r ∈ Icc a t, |field (Y r) - field (Z r)| ≤ K) (x : ℝ) :
    |anchored (u t) x - anchored (v t) x| ≤ 2 * (dist (Y a) (Z a) + 7*K*(t-a)) := by
  have hr : Ici (0 : ℝ) ∈ 𝓝[>] a :=
    mem_of_superset self_mem_nhdsWithin (fun _ h => ha.trans (le_of_lt h))
  have h₁ := (hu.path a ha).mono_of_mem_nhdsWithin hr
  have h₂ := (hv.path a ha).mono_of_mem_nhdsWithin hr
  have hf : Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((h₁.tendsto.dist h₂.tendsto).add
    ((hf.const_sub t).const_mul (7*K))).const_mul 2
  refine ge_of_tendsto hh ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hs' := ha.trans_lt hs.1
  have he := hu.primitive_estimate hv hε hs' hK (b := t)
    (fun r hr => hk r (Icc_subset_Icc_left hs.1.le hr)) t (right_mem_Icc.mpr hs.2.le)
  have he₀ := he 0
  simp only [primitive,anchored,intervalIntegral.integral_same,zero_add] at he₀
  have he₁ := he x
  rw [primitive,primitive, add_sub_add_comm] at he₁
  have hl := abs_sub (anchored (u t) x - anchored (v t) x +
    (anchorFlux ε s Y u t - anchorFlux ε s Z v t)) (anchorFlux ε s Y u t - anchorFlux ε s Z v t)
  rw [add_sub_cancel_right] at hl
  exact hl.trans (by rw [two_mul]; exact add_le_add he₁ he₀)

theorem anchored_left (hu : HasProfile ε Y u) (ht : 0 < t) :
    Tendsto (anchored (u t)) atBot (𝓝 (-(observe (Y t) / 4))) := by
  have he := hu.version t ht
  have hi := (observe_integrable (Y t)).congr (ae_restrict_of_ae he.symm)
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hi
  rw [observe,mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
    ← integral_congr_ae (ae_restrict_of_ae he), Measure.restrict_congr_set Iio_ae_eq_Iic]
  refine (intervalIntegral_tendsto_integral_Iic _ hi tendsto_id).neg.congr'
    (Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_symm x 0).symm

theorem observe_estimate (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hε : 0 < ε) (ha : 0 ≤ a) (ht : a < t) (hK : 0 ≤ K)
    (hk : ∀ r ∈ Icc a t, |field (Y r) - field (Z r)| ≤ K) :
    |observe (Y t) - observe (Z t)| ≤ 8 * (dist (Y a) (Z a) + 7*K*(t-a)) := by
  have hh := ha.trans_lt ht
  have he := le_of_tendsto ((hu.anchored_left hh).sub (hv.anchored_left hh)).abs
    (Eventually.of_forall (hu.anchored_estimate hv hε ha ht hK hk))
  rw [abs_le] at he ⊢
  constructor <;> linarith [he.1,he.2]

theorem eq_of_field (hu : HasProfile ε Y u) (hv : HasProfile ε Z v)
    (hε : 0 < ε) (ha : 0 ≤ a) (ht : a < t) (h₀ : Y a = Z a)
    (he : ∀ r ∈ Icc a t, field (Y r) = field (Z r)) :
    Y t = Z t := by
  have hp := ha.trans_lt ht
  have hz : anchored (u t) = anchored (v t) := by
    funext x
    have hw := hu.anchored_estimate hv hε ha ht (le_refl 0)
      (fun r hr => by simp [he r hr]) x
    simpa [h₀,sub_eq_zero] using hw
  have hf : u t = v t := by
    funext x
    have h := anchored_deriv (hu.profile.space hp) x
    rw [hz] at h
    exact h.unique (anchored_deriv (hv.profile.space hp) x)
  have hq := hu.version t hp
  rw [hf] at hq
  exact data_ext (hq.symm.trans (hv.version t hp)) (he _ (right_mem_Icc.mpr ht.le))

end HasProfile
end PeriodicFronts
