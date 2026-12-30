module
public import Solutions.StripTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-point maximum principle for even slopes

An increase away from the centre would give a positive maximum at a pair
with |x| < y. The first point would be a local minimum and the second a
local maximum. This also handles the point x = 0 without one-sided tests.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {v : ST} {a b x y t K δ : ℝ}

def weightedGap (K : ℝ) (v : ST) (t x y : ℝ) : ℝ :=
  exp (-(K+1)*t) * (v t y - v t x)

theorem weightedGap_bound (hK : 0 ≤ K) (ht : 0 < t) (hδ : 0 < δ)
    (h : δ ≤ weightedGap K v t x y) : δ ≤ v t y - v t x := by
  have he : exp (-(K+1)*t) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le)
  exact h.trans (mul_le_of_le_one_left
    (pos_of_mul_pos_right (hδ.trans_le h) (exp_pos _).le).le he)

private theorem maximum_pair (hv : OnStrips v) (ha : 0 < a) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hh : ∃ R : ℝ, ∀ z, R ≤ z → ∀ t ∈ Icc a b, v t z < δ)
    (hw : ∃ s ∈ Icc a b, ∃ x y : ℝ, |x| ≤ y ∧ δ ≤ weightedGap K v s x y) :
    ∃ t ∈ Icc a b, ∃ x y : ℝ, |x| ≤ y ∧ δ ≤ weightedGap K v t x y ∧
      ∀ s ∈ Icc a b, ∀ z w : ℝ, |z| ≤ w → weightedGap K v s z w ≤ weightedGap K v t x y := by
  obtain ⟨R,hr⟩ := hh
  let S := (Icc a b ×ˢ Icc (-R) R ×ˢ Icc 0 R) ∩
    {p : ℝ × ℝ × ℝ | |p.2.1| ≤ p.2.2}
  have hc : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (continuous_fst.comp continuous_snd).abs (continuous_snd.comp continuous_snd))
  have hm : ∀ s ∈ Icc a b, ∀ x y : ℝ, |x| ≤ y → δ ≤ weightedGap K v s x y → (s,x,y) ∈ S := by
    intro s hs x y hxy h
    have hg := weightedGap_bound hK (ha.trans_le hs.1) hδ h
    have hy : y ≤ R := le_of_not_gt (fun hh => by
      linarith only [hr y hh.le s hs,hn _ hs x,hg])
    exact ⟨⟨hs,abs_le.mp (hxy.trans hy),(abs_nonneg _).trans hxy,hy⟩,hxy⟩
  let g := fun p : ℝ × ℝ × ℝ => weightedGap K v p.1 p.2.1 p.2.2
  have hg : ContinuousOn g S := by
    have h : ∀ p ∈ S, 0 < p.1 := fun _ hp => ha.trans_le hp.1.1.1
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      ((hv.cont.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)).continuousOn (fun p hp => ⟨h p hp,mem_univ _⟩)).sub
       (hv.cont.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)).continuousOn (fun p hp => ⟨h p hp,mem_univ _⟩)))
  obtain ⟨s,hs,z,w,hz,hw⟩ := hw
  have hs' := hm _ hs _ _ hz hw
  obtain ⟨⟨t,x,y⟩,ht,ht'⟩ := hc.exists_isMaxOn ⟨_,hs'⟩ hg
  have hi : δ ≤ weightedGap K v t x y := hw.trans (ht' hs')
  refine ⟨t,ht.1.1,x,y,ht.2,hi,?_⟩
  intro r h z w hz
  rcases le_total δ (weightedGap K v r z w) with hl|hl
  · exact ht' (hm _ h _ _ hz hl)
  exact hl.trans hi

theorem two_point (hK : 0 ≤ K) (hb : 0 < b) (hv : OnStrips v)
    (hn : ∀ t ∈ Ioc 0 b, ∀ z, 0 ≤ v t z)
    (he : ∀ t ∈ Ioc 0 b, ∀ z, v t |z| = v t z)
    (hh : ∀ a, 0 < a → ∀ δ, 0 < δ → ∃ R : ℝ, ∀ z, R ≤ z → ∀ t ∈ Icc a b, v t z < δ)
    (hi : ∀ δ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : ℝ, |x| ≤ y → v t y - v t x < δ)
    (hd : ∀ t ∈ Ioc 0 b, ∀ x y, v t x < v t y →
      IsLocalMin (v t) x → IsLocalMax (v t) y →
      ∃ p, HasDerivAt (fun r => v r y - v r x) p t ∧ p ≤ K*(v t y-v t x))
    {x y : ℝ} (hxy : |x| ≤ y) : v b y ≤ v b x := by
  by_contra! h
  let δ := weightedGap K v b x y
  have hδ : 0 < δ := mul_pos (exp_pos _) (sub_pos.mpr h)
  obtain ⟨a,ha,h₀⟩ := (Eventually.and (Ioo_mem_nhdsGT hb :
    ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 b) (hi δ hδ)).exists
  obtain ⟨t,ht,z,w,hz,hg,hm⟩ := maximum_pair hv ha.1 hK hδ
    (fun _ hs => hn _ ⟨ha.1.trans_le hs.1,hs.2⟩) (hh _ ha.1 _ hδ)
    ⟨b,right_mem_Icc.mpr ha.2.le,x,y,hxy,le_rfl⟩
  have ht' : t ∈ Ioc 0 b := ⟨ha.1.trans_le ht.1,ht.2⟩
  have hvw := weightedGap_bound hK ht'.1 hδ hg
  have hzw := sub_pos.mp (hδ.trans_le hvw)
  have hat : a < t := ht.1.lt_of_ne (by rintro rfl; exact (h₀ z w hz).not_ge hvw)
  have hz' : |z| < w := hz.lt_of_ne (fun hh => hzw.ne ((he t ht' z).symm.trans (congrArg (v t) hh)))
  have hmax : ∀ r s : ℝ, |r| ≤ s → v t s - v t r ≤ v t w - v t z :=
    fun r s hrs => le_of_mul_le_mul_left (hm t ht r s hrs) (exp_pos _)
  have h₁ : IsLocalMin (v t) z := by
    filter_upwards [(continuous_abs.tendsto z).eventually_lt_const hz'] with r hr
    change v t z ≤ v t r
    linarith only [hmax r w hr.le]
  have h₂ : IsLocalMax (v t) w := by
    filter_upwards [Ioi_mem_nhds hz'] with s hs
    change v t s ≤ v t w
    linarith only [hmax z s (le_of_lt hs)]
  obtain ⟨p,hp,hp'⟩ := hd _ ht' z w hzw h₁ h₂
  have hj := ((((hasDerivAt_id' t).const_mul (-(K+1))).exp).fun_mul hp)
  have hk := deriv_left_sign hat hj.hasDerivWithinAt
    (fun r hr => hm r (Icc_subset_Icc_right ht.2 hr) z w hz)
  have hl := mul_lt_mul_of_pos_left (show p < (K+1)*(v t w-v t z) by
    linarith only [hp',hzw]) (exp_pos (-(K+1)*t))
  linarith only [hl,hk]

end PeriodicFronts
