module
public import Solutions.OffsetSensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two scalar barriers with a quadratic cutoff at the folds

Tilt the observation by a small multiple of a squared positive part.
The sign of the field term is used only on its corresponding side of
the fold. This removes the need for a first excursion in the past.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η E s b P ρ k : ℝ} {K : Set (X d)}

theorem cut_square (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0)^2) (2*max x 0) x := by
  have hl (hx : x ≤ 0) :
      HasDerivWithinAt (fun z : ℝ => (max z 0)^2) (2*max x 0) (Iic 0) x := by
    rw [max_eq_right hx,mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
      (fun z hz => by rw [max_eq_right hz]; norm_num) (by rw [max_eq_right hx]; norm_num)
  have hr (hx : 0 ≤ x) :
      HasDerivWithinAt (fun z : ℝ => (max z 0)^2) (2*max x 0) (Ici 0) x := by
    rw [max_eq_left hx]
    exact (((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)).hasDerivWithinAt.congr
      (fun z hz => by rw [max_eq_left hz]) (by rw [max_eq_left hx])
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (hl hx.le).hasDerivAt (Iic_mem_nhds hx)
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    exact (hl hx.le).union (hr hx.ge)
  exact (hr hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem field_numbers : -1 < jMinus ∧ jMinus < eL ∧ eL < -(3/10) ∧
    1/5 < eR ∧ eR < jPlus ∧ jPlus < 1 ∧ sHigh < 4 := by
  have h₁ : 3 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √10 < 7/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < √10 := by positivity
  rw [fold_values.2.1]
  unfold eL eR jMinus jPlus
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> linarith

theorem el_bound : eL ∈ Ioo (-1) (-(3/10)) :=
  ⟨field_numbers.1.trans field_numbers.2.1,field_numbers.2.2.1⟩
theorem er_bound : eR ∈ Ioo (1/5) 1 :=
  ⟨field_numbers.2.2.2.1,field_numbers.2.2.2.2.1.trans field_numbers.2.2.2.2.2.1⟩
theorem high_bound : sHigh < 4 := field_numbers.2.2.2.2.2.2

theorem R_le_high (h : eL ≤ E) : R E ≤ sHigh := by
  rcases le_total E eR with he|he
  · exact R_middle.monotoneOn ⟨h,he⟩ (right_mem_Icc.mpr (h.trans he)) he
  exact R_right.antitoneOn self_mem_Ici he he

theorem low_le_R (h : E ≤ eR) : sLow ≤ R E := by
  rcases le_total E eL with he|he
  · exact R_left.antitoneOn he self_mem_Iic he
  exact R_middle.monotoneOn (left_mem_Icc.mpr (he.trans h)) ⟨he,h⟩ he

theorem Invariant.electric_upper (h : Invariant ε η K) {p : X d} (hp : p ∈ K) :
    stateField p ≤ 2 := by
  obtain ⟨_,_,M,_,_,hm,_,he⟩ := h.field_range ⟨p,hp⟩
  refine (show stateField p ≤ stateField M from hm hp).trans ?_
  by_contra! hc
  exact (cubic_outer hc.le).1.not_ge
    (he.ge.trans' ((neg_nonpos.mpr (sq_nonneg _)).trans (observation_nonneg (base M))))

theorem fast_tilt (hρ : 0 < ρ) (hη : 0 < η) (hη' : 500*η < ρ^2)
    {v w : ℝ} (hv : ρ ≤ v) (hw : 1/5 ≤ w) :
    20 < ρ * (w * (beta*v/η)) := by
  rw [beta,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hη]
  have h₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ ρ*v by have := hρ.trans_le hv; positivity)
  linarith only [hη',hη,h₁,mul_le_mul_of_nonneg_left hv hρ.le]

theorem upper_tilt_negative (hρ : 0 < ρ) (hη : 0 < η) (hη' : 500*η < ρ^2)
    (hE : E ≤ 2) (hs : sHigh+ρ ≤ s) (hb : b ∈ Ioc (0:ℝ) 1)
    (hp : P < 1) (hk : P < b/2) :
    b*F E+P+ρ*(2*max (E-eL) 0*(beta*(R E-s)/η)) < 0 := by
  rcases le_total E (-(1/10)) with he|he
  · have h₁ : ρ*(2*max (E-eL) 0*(beta*(R E-s)/η)) ≤ 0 := by
      rcases le_total E eL with hl|hl
      · rw [max_eq_right (sub_nonpos.mpr hl)]
        simp
      have h₂ := R_le_high hl
      exact mul_nonpos_of_nonneg_of_nonpos hρ.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num [beta])
            (by linarith)) hη.le))
    unfold F
    linarith only [h₁,hk,hb.1,mul_le_mul_of_nonneg_left he hb.1.le]
  have hl : eL ≤ E := by linarith [el_bound.2]
  have h₁ := fast_tilt hρ hη hη' (v := s-R E) (w := 2*max (E-eL) 0)
    (by linarith [R_le_high hl]) (by linarith [el_bound.2,le_max_left (E-eL) 0])
  unfold F
  rw [← neg_sub (R E),mul_neg,neg_div,mul_neg,mul_neg] at h₁
  linarith only [hp,h₁,hb.2,mul_le_mul_of_nonneg_left hE hb.1.le]

end PeriodicFronts
