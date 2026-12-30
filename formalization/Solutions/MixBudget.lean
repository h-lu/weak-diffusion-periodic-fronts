module
public import Solutions.MixContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A budget with integrable growth and continuous lower tests
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

def credit (l b : ℝ) (f : ℝ → ℝ) (t : ℝ) := b + ∫ s in l..t, f s

theorem credit_left (l b : ℝ) (f : ℝ → ℝ) : credit l b f l = b := by simp [credit]

theorem credit_cont (hl : l ≤ r) (hi : IntegrableOn f (Icc l r)) (b : ℝ) :
    ContinuousOn (credit l b f) (Icc l r) := by
  have hm := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc l r) by rwa [uIcc_of_le hl])
  rw [uIcc_of_le hl] at hm
  exact continuousOn_const.add hm

theorem credit_nonneg (hb : 0 ≤ b) (hf : ∀ u ∈ Icc l r, 0 ≤ f u) (ht : t ∈ Icc l r) :
    0 ≤ credit l b f t :=
  add_nonneg hb (intervalIntegral.integral_nonneg ht.1
    (fun _ hu => hf _ (Icc_subset_Icc_right ht.2 hu)))

theorem credit_diff (hi : IntegrableOn f (Icc l r)) (hs : s ∈ Icc l t) (ht : t ∈ Icc l r)
    (hh : ∀ u ∈ Icc s t, c ≤ f u) (b : ℝ) :
    (t-s)*c ≤ credit l b f t-credit l b f s := by
  have hi' (a d : ℝ) (ha : l ≤ a) (hd : d ≤ r) (had : a ≤ d) :
      IntervalIntegrable f volume a d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le had).mpr (hi.mono_set (Icc_subset_Icc ha hd))
  rw [credit,credit,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi' l t le_rfl ht.2 ht.1)
      (hi' l s le_rfl (hs.2.trans ht.2) hs.1)]
  have hh' := intervalIntegral.integral_mono_on hs.2 (intervalIntegrable_const (c := c))
    (hi' s t hs.1 ht.2 hs.2) hh
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hh'

/-- The left slope test uses only a continuous local minorant of the
integrable growth of the budget. Its value at any clock cut is irrelevant. -/
theorem no_past_max (hi : IntegrableOn f (Icc l r)) (ht : t ∈ Ioo l r)
    (hv : HasDerivAt v p t) (hs : s < t) (hm : ∀ u ∈ Icc s t,
      v u-credit l b f u ≤ v t-credit l b f t)
    (hc : ContinuousAt h t) (hh : ∀ᶠ u in 𝓝 t, h u ≤ f u) (hp : p < h t) : False := by
  obtain ⟨z,hz,hz'⟩ := exists_between hp
  have he : ∀ᶠ u in 𝓝 t, u ∈ Ioo s r ∧ u ∈ Ioo l r ∧ z ≤ f u := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo s r from ⟨hs,ht.2⟩),
      isOpen_Ioo.mem_nhds ht,hc.tendsto.eventually_const_le hz',hh] with u hu hu' ha hb
    exact ⟨hu,hu',ha.trans hb⟩
  obtain ⟨a,d,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨u,hu,hu'⟩ := exists_between h₁.1
  have hu'' := h₂ (show u ∈ Ioo a d from ⟨hu,hu'.trans h₁.2⟩)
  have hd := hv.fun_sub ((hasDerivAt_id' t).mul_const z)
  suffices ha : 0 ≤ p-1*z by linarith only [ha,hz]
  refine deriv_left_sign hu' hd.hasDerivWithinAt ?_
  intro w hw
  have hl (q : ℝ) (hq : q ∈ Icc w t) : z ≤ f q :=
    (h₂ (show q ∈ Ioo a d from ⟨hu.trans_le (hw.1.trans hq.1),hq.2.trans_lt h₁.2⟩)).2.2
  have hj := credit_diff hi (show w ∈ Icc l t from
    ⟨hu''.2.1.1.le.trans hw.1,hw.2⟩) (Ioo_subset_Icc_self ht) hl b
  linarith only [hj,hm w ⟨hu''.1.1.le.trans hw.1,hw.2⟩]

end Mix

end PeriodicFronts
