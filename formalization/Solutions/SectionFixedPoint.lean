module
public import Solutions.Brouwer.Simplex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Compact returns in coordinates with convex image

Only the closure of the returned data has to be compact and contained
in the section. Approximate fixed points are built using a finite
partition of unity in the original metric. Their coordinates are
convex combinations of the coordinates of nearby returned data.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Metric OAI.GeneralMahler
open scoped Topology
set_option autoImplicit false
variable {X J I : Type*} [MetricSpace X] {S K : Set X} {f : X → X} {g : X → J → ℝ}

structure SectionCoordinates (S : Set X) (g : X → J → ℝ) : Prop where
  convex : Convex ℝ (g '' S)
  cont : ∀ i, ContinuousOn (fun x => g x i) S
  recover : ∀ p ∈ S, ∀ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ S) →
    (∀ i, Tendsto (fun n => g (u n) i) atTop (𝓝 (g p i))) → Tendsto u atTop (𝓝 p)

theorem SectionCoordinates.lift (h : SectionCoordinates S g) [Fintype I] [Nonempty X] (c : I → X)
    (hc : ∀ i, c i ∈ S) :
    ∃ s : (I → ℝ) → X, MapsTo s (simplexSet I) S ∧ ContinuousOn s (simplexSet I) ∧
      ∀ w ∈ simplexSet I, g (s w) = ∑ i, w i • g (c i) := by
  let A : (I → ℝ) → J → ℝ := fun w => ∑ i, w i • g (c i)
  have he (w : I → ℝ) (hw : w ∈ simplexSet I) : A w ∈ g '' S :=
    h.convex.sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => mem_image_of_mem _ (hc i))
  let s : (I → ℝ) → X := fun w => Function.invFunOn g S (A w)
  have hs (w : I → ℝ) (hw : w ∈ simplexSet I) : s w ∈ S ∧ g (s w) = A w :=
    Function.invFunOn_pos (he w hw)
  refine ⟨s,fun _ hw => (hs _ hw).1,?_,fun w hw => (hs w hw).2⟩
  intro w hw
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  obtain ⟨hv',hm⟩ := tendsto_nhdsWithin_iff.mp hv
  apply h.recover _ (hs w hw).1 _ (hm.mono fun _ hn => (hs _ hn).1)
  intro i
  have ha : Continuous (fun w => A w i) := by
    simp only [A,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  rw [(hs w hw).2]
  refine ((ha.tendsto _).comp hv').congr' ?_
  filter_upwards [hm] with n hn
  exact (congrFun (hs _ hn).2 _).symm

theorem metric_weights (hk : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (t : Set X) (_ : Fintype t) (_ : Nonempty t), t ⊆ K ∧
      ∃ w : X → t → ℝ, ContinuousOn w K ∧ MapsTo w K (simplexSet t) ∧
      ∀ x ∈ K, ∀ i : t, w x i ≠ 0 → dist i.val x < r := by
  classical
  obtain ⟨t,ht,hfin,hcov⟩ := hk.finite_cover_balls hr
  let : Fintype t := hfin.fintype
  have hi (x : X) (hx : x ∈ K) : ∃ i : t, dist i.val x < r := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨y,hy⟩, (dist_comm _ _).trans_lt hxy⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,_⟩ := hi x hx
  let G (i : t) (x : X) := max (r-dist i.val x) 0
  let H (x : X) := ∑ i : t, G i x
  have hg (i : t) : Continuous (G i) := by unfold G; fun_prop
  have hn (i : t) (x : X) : 0 ≤ G i x := le_max_right _ _
  have hh : Continuous H := continuous_finsetSum _ fun i _ => hg i
  have hp (x : X) (hx : x ∈ K) : 0 < H x := by
    obtain ⟨j,hj⟩ := hi x hx
    exact (lt_max_of_lt_left (sub_pos.mpr hj)).trans_le
      (Finset.single_le_sum (f := fun i => G i x) (fun i _ => hn i x) (Finset.mem_univ j))
  refine ⟨t,inferInstance,⟨i⟩,ht,fun x i => G i x / H x,?_,?_,?_⟩
  · exact continuousOn_pi.mpr fun i => (hg i).continuousOn.div hh.continuousOn
      (fun _ hx => (hp _ hx).ne')
  · intro x hx
    exact ⟨fun i => div_nonneg (hn i _) (hp _ hx).le,
      by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ (hp _ hx).ne'⟩
  intro x _ i he
  by_contra! hu
  exact he (by simp only [G,max_eq_right (sub_nonpos.mpr hu),zero_div])


theorem SectionCoordinates.approx (h : SectionCoordinates S g)
    (hk : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ S)
    (hf : ContinuousOn f S) (hm : MapsTo f S K) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ S, ∀ i : J, ∀ a b : ℝ,
      (∀ z ∈ S, dist z (f x) < r → |g z i-a| ≤ b) → |g x i-a| ≤ b := by
  classical
  obtain ⟨t,ht,hI,hsub,w,hw,hw',hw''⟩ := metric_weights hk hne hr
  have : Nonempty X := hne.to_subtype.map Subtype.val
  obtain ⟨s,hs',hc,he⟩ := h.lift (fun i : t => i.val) (fun i => hs (hsub i.property))
  obtain ⟨u,hu,heq⟩ := BrouwerSimplex (w ∘ f ∘ s) (hw'.comp (hm.comp hs'))
    (hw.comp (hf.comp hc hs') (hm.comp hs'))
  refine ⟨s u,hs' hu,?_⟩
  intro i a b hb
  have hm' (j : t) (hj : u j ≠ 0) : |g j.val i - a| ≤ b :=
    hb _ (hs (hsub j.property)) (hw'' _ (hm (hs' hu)) j (by rwa [← congrFun heq j] at hj))
  have ha : g (s u) i - a = ∑ j : t, u j * (g j.val i-a) := by
    rw [he u hu,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      hu.2,one_mul]
  rw [ha]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : t, u j*b := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (hu.1 j)]
      by_cases hj : u j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left (hm' j hj) (hu.1 j)
    _ = b := by rw [← Finset.sum_mul,hu.2,one_mul]

theorem SectionCoordinates.fixed_point (h : SectionCoordinates S g)
    (hk : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ S)
    (hf : ContinuousOn f S) (hm : MapsTo f S K) :
    ∃ x ∈ S, f x = x := by
  let r (n : ℕ) : ℝ := 1/(n+1:ℝ)
  choose u hu he using fun n => h.approx hk hne hs hf hm (show 0 < r n by unfold r; positivity)
  obtain ⟨p,hp,φ,hφ,hl⟩ := hk.tendsto_subseq (x := f ∘ u) (fun n => hm (hu n))
  have hr : Tendsto (r ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hh : ∀ᶠ n in atTop, (u ∘ φ) n ∈ S := Eventually.of_forall fun n => hu (φ n)
  have h₀ : Tendsto (u ∘ φ) atTop (𝓝 p) := by
    apply h.recover p (hs hp) _ hh
    intro i
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨s,hs',hu⟩ := Metric.continuousWithinAt_iff.mp (h.cont i _ (hs hp)) _ (half_pos hδ)
    filter_upwards [Metric.tendsto_nhds.mp hl _ (half_pos hs'),hr.eventually_lt_const
      (half_pos hs')] with n hn hn'
    rw [Real.dist_eq]
    refine (he _ i (g p i) (δ/2) ?_).trans_lt (half_lt_self hδ)
    intro z hz hz'
    have ht : dist z p < s := by
      refine (dist_triangle z (f (u (φ n))) p).trans_lt ?_
      exact (add_lt_add (hz'.trans hn') hn).trans_eq (add_halves _)
    exact (Real.dist_eq _ _).symm.le.trans (hu hz ht).le
  have ht := (hf p (hs hp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h₀,hh⟩)
  exact ⟨p,hs hp,tendsto_nhds_unique ht hl⟩

end PeriodicFronts

