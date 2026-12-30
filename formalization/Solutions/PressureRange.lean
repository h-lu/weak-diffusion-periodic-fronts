module
public import Solutions.StatePressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The drift range traps the ratio of pressure to 1 − y²
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b c : ℝ}

theorem B_deriv (x : ℝ) : HasDerivAt B (-2*x) x :=
  (((hasDerivAt_id' x).fun_pow 2).const_sub 1).congr_deriv (by ring)

theorem B_cont : Continuous B := continuous_iff_continuousAt.mpr
  fun y => (B_deriv y).continuousAt

theorem curvature_at_contact {p g u : ℝ → ℝ} (hp : ContDiffAt ℝ ∞ p y)
    (hm : IsLocalMax (fun z => a*p z - g z) y)
    (hg : ∀ᶠ z in 𝓝 y, HasDerivAt g (u z) z) (hu : HasDerivAt u b y) :
    a * deriv (deriv p) y ≤ b := by
  have hd : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z => a*p z - g z) (a*deriv p z - u z) z := by
    have h₀ : ContDiffAt ℝ 1 p y := hp.of_le (by simp)
    filter_upwards [hg,h₀.eventually (by simp)] with z hz hz'
    exact (((hz'.differentiableAt (by simp)).hasDerivAt).const_mul a).fun_sub hz
  have he := ((smooth_derivAt hp).differentiableAt (by simp)).hasDerivAt
  exact sub_nonpos.mp (spatial_max_sign hm hd ((he.const_mul a).fun_sub hu)).2

theorem quadratic_contact {p : ℝ → ℝ} (hp : ContDiffAt ℝ ∞ p y)
    (hm : IsLocalMax (fun z => a*p z - b * B z) y) :
    a * deriv (deriv p) y ≤ -2*b :=
  curvature_at_contact hp hm (Eventually.of_forall (fun z => (B_deriv z).const_mul b))
    ((((hasDerivAt_id' _).const_mul (-2)).const_mul b).congr_deriv (by ring))

theorem closed_level_cases (hy : y ∈ Icc (-1:ℝ) 1) :
    y ∈ openLevels ∨ (y ∉ openLevels ∧ B y = 0) := by
  rcases hy.1.eq_or_lt with he|hl
  · right; rw [← he]; norm_num [openLevels,B]
  rcases hy.2.eq_or_lt with he|hu
  · right; rw [he]; norm_num [openLevels,B]
  exact Or.inl ⟨hl,hu⟩

namespace Invariant

theorem pressure_compare (h : Invariant ε η K) (hb : ∀ q ∈ K, a * scaledDrift ε q ≤ b)
    (hp : p ∈ K) (hy : y ∈ openLevels) :
    a * stateP p y ≤ b * B y := by
  have aux (c : ℝ) (hc : b < c) : a * stateP p y ≤ c * B y := by
    let f : X d × ℝ → ℝ := fun z => a * stateP z.1 z.2 - c * B z.2
    have hf : ContinuousOn f (K ×ˢ Icc (-1) 1) :=
      (continuousOn_const.mul (h.stateP_cont.mono (prod_mono Subset.rfl (subset_univ _)))).sub
        (continuous_const.mul (B_cont.comp continuous_snd)).continuousOn
    have hi : (p,y) ∈ K ×ˢ Icc (-1) 1 := ⟨hp,Ioo_subset_Icc_self hy⟩
    obtain ⟨⟨q,z⟩,⟨hq,hz⟩,hm⟩ := (h.compact.prod isCompact_Icc).exists_isMaxOn ⟨_,hi⟩ hf
    apply sub_nonpos.mp
    refine (show f (p,y) ≤ f (q,z) from hm hi).trans ?_
    rcases closed_level_cases hz with hz'|⟨hz',he⟩
    · obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hq
      have ht : IsLocalMax (fun t => a * stateP (Y t) z - c * B z) 0 :=
        Eventually.of_forall fun t => hm (show (Y t,z) ∈ K ×ˢ Icc (-1) 1 from ⟨(hY.2 t).1,hz⟩)
      have hs : IsLocalMax (fun y => a * stateP (Y 0) y - c * B y) z :=
        Eventually.mono (Icc_mem_nhds hz'.1 hz'.2) fun y hy' => hm
          (show (Y 0,y) ∈ K ×ˢ Icc (-1) 1 from ⟨hq,hy'⟩)
      have hv := ht.hasDerivAt_eq_zero
        (((hn.stateP_time h.visc 0 hz').const_mul a).sub_const _)
      have hw := quadratic_contact (hn.stateP_smooth 0 hz') hs
      rw [mul_left_comm] at hv
      have h₀ := (mul_eq_zero.mp hv).resolve_left
        (mul_pos h.visc (sq_pos_of_pos (h.stateP_pos hq hz'))).ne'
      exfalso
      linarith only [hw,h₀,hb _ hq,hc]
    change a * stateP q z - c * B z ≤ 0
    rw [stateP_zero _ hz',he,mul_zero,mul_zero,sub_self]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi b) tendsto_id).mul_const (B y))
    (Eventually.mono self_mem_nhdsWithin aux)

theorem pressure_bounds (h : Invariant ε η K)
    (hr : ∀ q ∈ K, scaledDrift ε q ∈ Icc a b) (hp : p ∈ K) (hy : y ∈ openLevels) :
    a * B y ≤ stateP p y ∧ stateP p y ≤ b * B y := by
  constructor
  · have hl := h.pressure_compare (a := -1) (b := -a) (fun q hq => by
      rw [neg_one_mul]; exact neg_le_neg (hr q hq).1) hp hy
    linarith
  simpa using h.pressure_compare (a := 1) (b := b) (fun q hq => by
    rw [one_mul]; exact (hr q hq).2) hp hy

theorem ratio_bounds (h : Invariant ε η K)
    (hr : ∀ q ∈ K, scaledDrift ε q ∈ Icc a b) (hp : p ∈ K) (hy : y ∈ openLevels) :
    pressureRatio p y ∈ Icc a b :=
  ⟨(le_div_iff₀ (B_pos hy)).mpr (h.pressure_bounds hr hp hy).1,
    (div_le_iff₀ (B_pos hy)).mpr (h.pressure_bounds hr hp hy).2⟩

end Invariant
end PeriodicFronts

