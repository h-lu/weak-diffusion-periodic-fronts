module
public import Solutions.MiddleBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Propagation of a quadratic pressure envelope over finite times
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C e w M T : ℝ}

def pressureUpper (p : X d) (e w M : ℝ) :=
  ∀ y ∈ openLevels, e*stateP p y ≤ M * B y + w

namespace MiddleBox

theorem pos (h : MiddleBox ε η K a b C) : 0 < C := one_pos.trans_le h.large

theorem drift_room (h : MiddleBox ε η K a b C) (hp : p ∈ K) (hq : q ∈ K)
    (he : |e| = 1) (hw : w ≤ b-a) (hu : pressureUpper p e w M) :
    e*scaledDrift ε q ≤ M + 2*(b-a) := by
  have hv := h.ratio_bounds h.bounds hp (levels_open zero_level)
  have hb := h.bounds _ hq
  have hd : |scaledDrift ε q - pressureRatio p 0| ≤ b-a :=
    abs_le.mpr ⟨by linarith only [hv.2,hb.1],by linarith only [hv.1,hb.2]⟩
  have hl := (signed_le he _).trans hd
  have hx := hu 0 (levels_open zero_level)
  rw [pressureRatio,show B 0 = 1 by norm_num [B],div_one] at hl
  rw [show B 0 = 1 by norm_num [B],mul_one] at hx
  linarith only [hx,hl,hw]

theorem ratio_drift_diff (h : MiddleBox ε η K a b C) (hp : p ∈ K) (hq : q ∈ K)
    (hy : y ∈ openLevels) :
    |pressureRatio p y - scaledDrift ε q| ≤ b-a := by
  have hv := h.ratio_bounds h.bounds hp hy
  have hb := h.bounds _ hq
  exact abs_le.mpr ⟨by linarith only [hv.1,hb.2],by linarith only [hv.2,hb.1]⟩

theorem pressure_limit (h : MiddleBox ε η K a b C) (hp : p ∈ K) (hy : y ∈ openLevels) :
    (stateP p y)^2 ≤ C^2 :=
  pow_le_pow_left₀ (h.stateP_pos hp hy).le ((h.pressure _ hp _ hy).2.trans
    (mul_le_of_le_one_right h.pos.le (B_le_one y))) _

theorem upper_advance (h : MiddleBox ε η K a b C) (hY : CompleteIn ε η K Y)
    (hn : FullProfile ε Y n) (he : |e| = 1) (hw : w ∈ Ioc 0 (b-a))
    (hu : pressureUpper (Y 0) e w M) (ht : 0 ≤ t) :
    pressureUpper (Y t) e (w + 5*ε*C^2*(b-a)*t) M := by
  let L := 5*ε*C^2*(b-a)
  have hD := h.width
  have hε := h.visc
  have hC := h.pos
  have hL : 0 < L := by unfold L; positivity
  let f : ℝ × ℝ → ℝ := fun z => e*stateP (Y z.1) z.2 - M*B z.2 - L*z.1
  let S := Icc 0 t ×ˢ Icc (-1:ℝ) 1
  have hc : ContinuousOn f S := by
    have hy := continuousOn_univ.mp hY.1.1
    have hp : ContinuousOn (fun z : ℝ × ℝ => stateP (Y z.1) z.2) S :=
      h.stateP_cont.comp (f := fun z : ℝ × ℝ => (Y z.1,z.2))
        ((hy.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun z _ => ⟨(hY.2 _).1,mem_univ _⟩)
    exact ((continuousOn_const.mul hp).sub (continuous_const.mul
      (B_cont.comp continuous_snd)).continuousOn).sub
        (continuous_const.mul continuous_fst).continuousOn
  intro y hy
  have hi : (t,y) ∈ S := ⟨right_mem_Icc.mpr ht,Ioo_subset_Icc_self hy⟩
  obtain ⟨⟨s,x⟩,⟨hs,hx⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hi⟩ hc
  suffices hg : f (s,x) ≤ w by
    have hv := (show f (t,y) ≤ f (s,x) from hm hi).trans hg
    dsimp only [f,L] at hv
    linarith only [hv]
  change e*stateP (Y s) x - M*B x - L*s ≤ w
  change s ∈ Icc 0 t at hs
  change x ∈ Icc (-1:ℝ) 1 at hx
  rcases closed_level_cases hx with hx'|⟨hx',hz⟩
  · rcases hs.1.eq_or_lt with heq|hs'
    · rw [← heq,mul_zero]
      linarith only [hu x hx']
    have hm' : IsLocalMax (fun z => e*stateP (Y s) z - M*B z) x := by
      apply Eventually.mono (Icc_mem_nhds hx'.1 hx'.2)
      intro z hz
      exact (sub_le_sub_iff_right (L*s)).mp (show f (s,z) ≤ f (s,x) from
        hm (show (s,z) ∈ S from ⟨hs,hz⟩))
    have hd := quadratic_contact (hn.stateP_smooth s hx') hm'
    have hv := (((hn.stateP_time hε s hx').const_mul e).sub_const (M*B x)).fun_sub
      ((hasDerivAt_id' s).const_mul L)
    have hh := deriv_left_sign hs' hv.hasDerivWithinAt (fun r hr =>
      hm (show (r,x) ∈ S from ⟨Icc_subset_Icc_right hs.2 hr,hx⟩))
    have ha := h.drift_room (hY.2 0).1 (hY.2 s).1 he hw.2 hu
    have hb : e * (deriv (deriv (stateP (Y s))) x + 2*scaledDrift ε (Y s)) ≤ 4*(b-a) := by
      linarith only [hd,ha]
    have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ ε*(stateP (Y s) x)^2 by positivity)
    have hp := mul_le_mul_of_nonneg_left (h.pressure_limit (hY.2 s).1 hx')
      (show 0 ≤ ε*(b-a) by positivity)
    unfold L at hh
    exfalso
    linarith only [hh,hl,hp,show 0 < ε*C^2*(b-a) by positivity]
  rw [stateP_zero _ hx',hz,mul_zero,mul_zero]
  linarith only [hw.1,mul_nonneg hL.le hs.1]

end MiddleBox
end PeriodicFronts

