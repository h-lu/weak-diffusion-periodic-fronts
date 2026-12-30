module
public import Solutions.ModulusContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform gradient estimate without any time regularity of the coefficients
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace ParabolicBound
variable {f g : ST} {a C k L s r z u v V : ℝ}

def doubled (f : ST) (k L t x z s u v : ℝ) :=
  exp (k*(f s u-f s v))-L*|u-v|-(u-x)^2-(v-z)^2+(s-t)

theorem doubled_cont (h : ParabolicBound a C f g) (k L t x z : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => doubled f k L t x z p.1 p.2.1 p.2.2) := by
  have h₁ : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1) :=
    h.joint.comp (continuous_fst.prodMk continuous_snd.fst)
  have h₂ : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.2) :=
    h.joint.comp (continuous_fst.prodMk continuous_snd.snd)
  exact ((((Real.continuous_exp.comp (continuous_const.mul (h₁.sub h₂))).sub
      (continuous_const.mul (continuous_snd.fst.sub continuous_snd.snd).abs)).sub
    ((continuous_snd.fst.sub continuous_const).pow 2)).sub
    ((continuous_snd.snd.sub continuous_const).pow 2)).add (continuous_fst.sub continuous_const)

theorem doubled_time (h : ParabolicBound a C f g) (ht : r < s)
    (hk : 2 ≤ k) (he : 1 ≤ exp (k*(f s u-f s v)))
    (hu : g s u ≤ -1) (hv : -g s v ≤ -1)
    (hm : ∀ l ∈ Icc r s, doubled f k L t x z l u v ≤ doubled f k L t x z s u v) :
    False := by
  have hd := (((((((h.time s u).fun_sub (h.time s v)).const_mul k).exp).sub_const
    (L*|u-v|)).sub_const ((u-x)^2)).sub_const ((v-z)^2)).fun_add
      ((hasDerivAt_id' s).sub_const t)
  have hh := deriv_left_sign ht hd.hasDerivWithinAt hm
  have hp : 1 ≤ exp (k*(f s u-f s v))*k :=
    one_le_mul_of_one_le_of_one_le he (by linarith)
  have hl : g s u-g s v ≤ -2 := by linarith
  linarith only [hh,hp,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hp)]

theorem exp_bound (h : ParabolicBound a C f g) (hk : 2 ≤ k) (t u v : ℝ) :
    exp (k*(f t u-f t v)) ≤ exp (2*k*C) := by
  apply exp_le_exp.mpr
  have hh : f t u-f t v ≤ 2*C := by
    linarith only [(abs_le.mp (h.bound t u)).2,(abs_le.mp (h.bound t v)).1]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ k by linarith)]

theorem doubled_bound (h : ParabolicBound a C f g) (hk : 2 ≤ k)
    (hk' : 4*C+1 ≤ a*(k-2)) (t x z : ℝ) :
    exp (k*(f t x-f t z)) ≤ 1+(k+4)*exp (2*k*C)*|x-z| := by
  let V := exp (2*k*C)
  let L := (k+4)*V
  have hV : 1 ≤ V := by
    have := h.pos
    exact Real.one_le_exp (mul_nonneg (by linarith) this.le)
  have hL : 0 < L := mul_pos (by linarith) (zero_lt_one.trans_le hV)
  let S := Icc (t-V) t ×ˢ Icc (x-V) (x+V) ×ˢ Icc (z-V) (z+V)
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h₀ : (t,x,z) ∈ S := ⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩
  obtain ⟨⟨s,u,v⟩,⟨ht,hu,hv⟩,hm⟩ := hs.exists_isMaxOn ⟨_,h₀⟩
    (h.doubled_cont k L t x z).continuousOn
  change s ∈ Icc (t-V) t at ht
  change u ∈ Icc (x-V) (x+V) at hu
  change v ∈ Icc (z-V) (z+V) at hv
  by_contra! hn
  have hh : 1 < doubled f k L t x z s u v := by
    apply lt_of_lt_of_le _ (hm h₀)
    change 1 < doubled f k L t x z t x z
    simp only [doubled,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero]
    exact lt_sub_iff_add_lt.mpr hn
  unfold doubled at hh
  have he : exp (k*(f s u-f s v)) ≤ V := h.exp_bound hk s u v
  have hl := mul_nonneg hL.le (abs_nonneg (u-v))
  have hj := sq_nonneg (u-x)
  have hj' := sq_nonneg (v-z)
  have hi : 1 ≤ exp (k*(f s u-f s v)) := by linarith only [hh,hl,hj,hj',ht.2]
  have hne : u ≠ v := by
    intro hh'
    rw [hh',sub_self,mul_zero,exp_zero] at hh
    subst u
    linarith only [hh,hl,hj,hj',ht.2]
  have h₁ : (u-x)^2 < V := by linarith only [hh,hl,hj',ht.2,he]
  have h₂ : (v-z)^2 < V := by linarith only [hh,hl,hj,ht.2,he]
  have hu' : |u-x| < V := by nlinarith only [h₁,hV,sq_abs (u-x)]
  have hv' : |v-z| < V := by nlinarith only [h₂,hV,sq_abs (v-z)]
  refine h.doubled_time (r := t-V) (s := s) (t := t) (L := L) (x := x) (z := z)
    (by linarith only [hh,hl,hj,hj',he]) hk hi ?_ ?_ (fun r hr => hm
      (show (r,u,v) ∈ S from ⟨Icc_subset_Icc_right ht.2 hr,hu,hv⟩))
  · apply h.at_contact hk hk' rfl hi he h₁.le hne
    filter_upwards [Icc_mem_nhds (show x-V < u by linarith [(abs_lt.mp hu').1])
      (show u < x+V by linarith [(abs_lt.mp hu').2])] with w hw
    have ha : doubled f k L t x z s w v ≤ doubled f k L t x z s u v :=
      hm (show (s,w,v) ∈ S from ⟨ht,hw,hv⟩)
    unfold doubled at ha
    rw [add_le_add_iff_right,sub_le_sub_iff_right] at ha
    exact ha
  · have he' : exp (k*(-f s v- -f s u)) = exp (k*(f s u-f s v)) := by ring_nf
    apply h.neg.at_contact (b := -f s u) hk hk' rfl (hi.trans_eq he'.symm)
      (he'.le.trans he) h₂.le hne.symm
    filter_upwards [Icc_mem_nhds (show z-V < v by linarith [(abs_lt.mp hv').1])
      (show v < z+V by linarith [(abs_lt.mp hv').2])] with w hw
    have ha : doubled f k L t x z s u w ≤ doubled f k L t x z s u v :=
      hm (show (s,u,w) ∈ S from ⟨ht,hu,hw⟩)
    change expTest k L (-f s u) z u (fun l => -f s l) w ≤
      expTest k L (-f s u) z u (fun l => -f s l) v
    unfold doubled at ha
    unfold expTest
    rw [he',show -f s w- -f s u = f s u-f s w by ring,abs_sub_comm w u,abs_sub_comm v u]
    linarith only [ha]


theorem gradient (h : ParabolicBound a C f g) (hk : 2 ≤ k)
    (hk' : 4*C+1 ≤ a*(k-2)) (t x : ℝ) :
    |deriv (f t) x| ≤ (k+4)*exp (2*k*C)/k := by
  let L := (k+4)*exp (2*k*C)/k
  have hp : 0 < k := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hh (u v : ℝ) : f t u-f t v ≤ L*|u-v| := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,show k*L = (k+4)*exp (2*k*C) by unfold L; field_simp]
    linarith only [Real.add_one_le_exp (k*(f t u-f t v)),h.doubled_bound hk hk' t u v]
  have hL : LipschitzWith ⟨L,hl.le⟩ (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,Real.dist_eq]
    have hh' := hh v u
    rw [abs_sub_comm] at hh'
    exact abs_le.mpr ⟨by change -(L*|u-v|) ≤ _; linarith only [hh'],hh _ _⟩
  exact (Real.norm_eq_abs _).ge.trans (norm_deriv_le_of_lipschitz hL)

end ParabolicBound

theorem gradient_estimate (a C : ℝ) (ha : 0 < a) (hc : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ f g : ST, ParabolicBound a C f g →
      ∀ t x, |deriv (f t) x| ≤ L := by
  let k := 2+(4*C+1)/a
  have hk : 2 ≤ k := le_add_of_nonneg_right (by positivity)
  have hh : 4*C+1 ≤ a*(k-2) := by unfold k; field_simp; linarith
  have : 0 < k := by linarith
  exact ⟨(k+4)*exp (2*k*C)/k,by positivity,fun _ _ h => h.gradient hk hh⟩

end PeriodicFronts
