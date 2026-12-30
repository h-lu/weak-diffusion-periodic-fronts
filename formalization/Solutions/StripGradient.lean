module
public import Solutions.StripContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An interior gradient estimate with only past time derivatives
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

open ParabolicBound
variable {F₁ F₂ : ST}

namespace Strip
variable {f g : ST}

theorem doubled_bound (h : Strip a C l R f g) (hk : 2 ≤ k)
    (hk' : 4*C+1 ≤ a*(k-2)) (h₃ : l ≤ t-exp (2*k*C)) (h₄ : t ≤ R) (x z : ℝ) :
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
  have he : exp (k*(f s u-f s v)) ≤ V := h.exp_bound hk ⟨h₃.trans ht.1,ht.2.trans h₄⟩ u v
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
  have hst : s ∈ Ioc l R := ⟨h₃.trans_lt (by linarith only [hh,hl,hj,hj',he]),ht.2.trans h₄⟩
  refine h.doubled_time (r := t-V) (s := s) (t := t) (L := L) (x := x) (z := z) hst
    (by linarith only [hh,hl,hj,hj',he]) hk hi ?_ ?_ (fun r hr => hm
      (show (r,u,v) ∈ S from ⟨Icc_subset_Icc_right ht.2 hr,hu,hv⟩))
  · apply h.at_contact hst hk hk' rfl hi he h₁.le hne
    filter_upwards [Icc_mem_nhds (show x-V < u by linarith [(abs_lt.mp hu').1])
      (show u < x+V by linarith [(abs_lt.mp hu').2])] with w hw
    have ha : doubled f k L t x z s w v ≤ doubled f k L t x z s u v :=
      hm (show (s,w,v) ∈ S from ⟨ht,hw,hv⟩)
    unfold doubled at ha
    rw [add_le_add_iff_right,sub_le_sub_iff_right] at ha
    exact ha
  · have he' : exp (k*(-f s v- -f s u)) = exp (k*(f s u-f s v)) := by ring_nf
    apply h.neg.at_contact (b := -f s u) hst hk hk' rfl (hi.trans_eq he'.symm)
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


theorem gradient (h : Strip a C l R f g) (hk : 2 ≤ k)
    (hk' : 4*C+1 ≤ a*(k-2)) (h₃ : l ≤ t-exp (2*k*C)) (h₄ : t ≤ R) (x : ℝ) :
    |deriv (f t) x| ≤ (k+4)*exp (2*k*C)/k := by
  let L := (k+4)*exp (2*k*C)/k
  have hp : 0 < k := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hh (u v : ℝ) : f t u-f t v ≤ L*|u-v| := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,show k*L = (k+4)*exp (2*k*C) by unfold L; field_simp]
    linarith only [Real.add_one_le_exp (k*(f t u-f t v)),h.doubled_bound hk hk' h₃ h₄ u v]
  have hL : LipschitzWith ⟨L,hl.le⟩ (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,Real.dist_eq]
    have hh' := hh v u
    rw [abs_sub_comm] at hh'
    exact abs_le.mpr ⟨by change -(L*|u-v|) ≤ _; linarith only [hh'],hh _ _⟩
  exact (Real.norm_eq_abs _).ge.trans (norm_deriv_le_of_lipschitz hL)

end Strip

theorem strip_estimate (a C : ℝ) (ha : 0 < a) (hc : 0 < C) :
    ∃ V L : ℝ, 0 < V ∧ 0 < L ∧ ∀ l r : ℝ, ∀ f g : ST, Strip a C l r f g →
      ∀ t : ℝ, l ≤ t-V → t ≤ r → ∀ x, |deriv (f t) x| ≤ L := by
  let k := 2+(4*C+1)/a
  have hk : 2 ≤ k := le_add_of_nonneg_right (by positivity)
  have hh : 4*C+1 ≤ a*(k-2) := by unfold k; field_simp; linarith
  have : 0 < k := by linarith
  exact ⟨exp (2*k*C),(k+4)*exp (2*k*C)/k,by positivity,by positivity,
    fun _ _ _ _ h _ => h.gradient hk hh⟩


end PastFlow

end Attract

end PeriodicFronts
