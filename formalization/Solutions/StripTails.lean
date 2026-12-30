module
public import Solutions.FrontSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Time-uniform spatial limits on positive time strips
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε d a b t δ : ℝ} {v w : ST} {E f : ℝ → ℝ} {Y : ℝ → D d}

theorem OnStrips.time_lip (hw : OnStrips w)
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => v s x) (w t x) t)
    (ha : 0 < a) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, |v t x - v s x| ≤ M * |t-s| := by
  obtain ⟨M,hM,hm⟩ := hw.bounded a b ha
  refine ⟨M,hM,fun s hs t ht x => ?_⟩
  simp only [← Real.norm_eq_abs]
  exact (convex_Icc a b : Convex ℝ (Icc a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc a b) (f := fun r => v r x) (f' := fun r => w r x)
    (fun r hr => (hd r (ha.trans_le hr.1) x).hasDerivWithinAt)
    (fun _ hr => by rw [Real.norm_eq_abs]; exact hm _ hr x) hs ht

theorem OnStrips.tail_right (hw : OnStrips w)
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => v s x) (w t x) t)
    (hl : ∀ t, 0 < t → Tendsto (v t) atTop (𝓝 0))
    (ha : 0 < a) (b : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ x, R ≤ x → ∀ t ∈ Icc a b, v t x < δ := by
  obtain ⟨M,_,hm⟩ := hw.time_lip hd (half_pos ha) (b+1)
  let S := {p : ℝ × ℝ | v p.2 p.1 < δ}
  have hs : S ∈ (atTop : Filter ℝ) ×ˢ 𝓝ˢ (Icc a b) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro s hs
    have hf := ((hl s (ha.trans_le hs.1)).comp
      (tendsto_fst (f := atTop) (g := 𝓝 s))).eventually_lt_const (half_pos hδ)
    have hg : Continuous (fun t => M * |t-s|) := by fun_prop
    have hj := (hg.tendsto s).eventually_lt_const (show M * |s-s| < δ/2 by
      simpa using half_pos hδ)
    have hi : s ∈ Icc (a/2) (b+1) :=
      ⟨(half_le_self ha.le).trans hs.1, by linarith [hs.2]⟩
    have hn := Icc_mem_nhds ((half_lt_self ha).trans_le hs.1) (show s < b+1 by linarith [hs.2])
    change ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 s, v p.2 p.1 < δ
    filter_upwards [hf,tendsto_snd.eventually hj,tendsto_snd.eventually hn] with p hp hp' hp''
    change v s p.1 < δ/2 at hp
    change M * |p.2-s| < δ/2 at hp'
    linarith only [hp,hp', (abs_le.mp (hm _ hi _ hp'' p.1)).2]
  obtain ⟨V,hV,h⟩ := mem_prod_iff_right.mp hs
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  exact ⟨R,fun x hx _ ht => hR x hx _ (subset_of_mem_nhdsSet hV ht)⟩

theorem UniformTrace.strip_bound (hi : UniformTrace v f) (hv : OnStrips v)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 b, ∀ x, |v t x| ≤ M := by
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hi 1 one_pos)
  obtain ⟨L,hL,hb⟩ := hv.bounded s b hs
  refine ⟨max L (K+1),hL.trans (le_max_left _ _),fun t ht x => ?_⟩
  rcases lt_or_ge t s with h|h
  · refine le_trans ?_ (le_max_right _ _)
    have he := hh (show t ∈ Ioo 0 s from ⟨ht.1,h⟩)
    change ∀ x, |v t x-f x| ≤ 1 at he
    rw [← sub_add_cancel (v t x) (f x)]
    exact (abs_add_le _ _).trans (by linarith [he x,hk x])
  exact (hb t ⟨h,ht.2⟩ x).trans (le_max_left _ _)

theorem Plan.Prescribed.slope_tail (h : Prescribed ε E Y) (hε : 0 < ε)
    (ha : 0 < a) (b : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ x, R ≤ x → ∀ t ∈ Icc a b, spatialD (scalarN ε Y) t (d+x) < δ := by
  have hu := h.regular hε
  have hd := (h.restarts hε).slope_regular hε h.coeff_cont hu
  have hw := (hu.fluxDD_strips h.coeff_cont).add ((OnStrips.const ε).mul hd.two)
  obtain ⟨R,hR⟩ := hw.tail_right
    (fun t ht x => (h.restarts hε).slope_time hε h.coeff_cont hu ht x)
    (fun t ht => ((h.hasProfile hε).slope_ends hu ht).2) ha b hδ
  exact ⟨R-d,fun x hx => hR (d+x) (by linarith)⟩

end PeriodicFronts
