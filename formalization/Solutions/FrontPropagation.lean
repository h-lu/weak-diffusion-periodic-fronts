module
public import Solutions.FrontTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reflection and ordering for the forward evolution of section data
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {A E : ℝ → ℝ} {u : ST} {Y : ℝ → D d} {M L : ℝ}

theorem ScalarEquation.front_sym (h : ScalarEquation ε A u) (hε : 0 < ε)
    (hc : ContinuousOn A (Ici 0)) (hp : Front p) (hi : UniformTrace u (frontN p))
    (ht : 0 < t) (x : ℝ) : u t (d-x) = 1-u t (d+x) := by
  have hf : UniformTrace (reflected (2*d) u) (frontN p) := by
    intro δ hδ
    filter_upwards [hi _ hδ] with s hs
    intro z
    have he := hs (2*d-z)
    rw [show 2*d-z = d-(z-d) by ring,hp.reflect,add_sub_cancel] at he
    rw [abs_le] at he ⊢
    unfold reflected
    rw [show 2*d-z = d-(z-d) by ring]
    constructor <;> linarith [he.1,he.2]
  have hl := h.le (h.reflect (2*d)) hε hc (fun _ hδ => hi.ordered hf le_rfl hδ) ht (d-x)
  have hr := (h.reflect (2*d)).le h hε hc (fun _ hδ => hf.ordered hi le_rfl hδ) ht (d-x)
  have he := le_antisymm hl hr
  rwa [reflected,show 2*d-(d-x) = d+x by ring] at he

theorem Front.trace_order (hp : Front p) (h : UniformTrace u (deriv (frontN p)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : ℝ, |x| ≤ y → u t (d+y) - u t (d+x) < δ := by
  filter_upwards [h _ (show 0 < δ/3 by positivity)] with t ht
  intro x y hxy
  linarith only [hp.order x y hxy,(abs_le.mp (ht (d+x))).1,(abs_le.mp (ht (d+y))).2,hδ]


theorem Front.future_pos (hp : Front p) (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : UniformTrace (spatialD (scalarN ε Y)) (deriv (frontN p)))
    (ht : 0 < t) (x : ℝ) : 0 < spatialD (scalarN ε Y) t x := by
  let v := spatialD (scalarN ε Y)
  have hv : OnStrips v := (h.regular hε).one
  obtain ⟨M,C,hM,hC,hd⟩ := h.slope_linear hε ht
  have h₀ : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, -v s y ≤ δ := by
    intro δ hδ
    filter_upwards [hi δ hδ] with s hs
    intro y
    unfold v
    linarith only [(abs_le.mp (hs y)).1,hp.pos y]
  have hn : ∀ s ∈ Ioc 0 t, ∀ y, 0 ≤ v s y := by
    intro s hs y
    apply neg_nonpos.mp
    exact linear_upper hε hM hC hv.neg hs.1
      (fun r hr z => (hd r ⟨hr.1,hr.2.trans hs.2⟩ z).neg) h₀ y
  obtain ⟨s,hs,hg⟩ := (Eventually.and (Ioo_mem_nhdsGT ht :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 t) (hi _ (half_pos (hp.pos d)))).exists
  have hy : 0 < v s d := by
    unfold v
    linarith only [(abs_le.mp (hg d)).1,hp.pos d]
  exact linear_strict hε hs.1 hs.2 hv (fun _ hr => hd _ ⟨hs.1.trans hr.1,hr.2⟩)
    (fun _ hr => hn _ ⟨hs.1.trans_le hr.1,hr.2⟩) hy x

private theorem front_slope_extrema {A : ℝ} (hε : 0 < ε) (hA : |A| ≤ M)
    {f : ℝ → ℝ} {w : ℝ → ℝ} {v : ST} {p q : ℝ}
    (hx : ContactDerivatives v t x
      (A * ((1-2*f x)*w x - 2*(v t x * v t x)) + ε*p) w p)
    (hy : ContactDerivatives v t y
      (A * ((1-2*f y)*w y - 2*(v t y * v t y)) + ε*q) w q)
    (hb : ∀ z, |v t z| ≤ L)
    (hh : v t x < v t y) (hm : IsLocalMin (v t) x) (hn : IsLocalMax (v t) y) :
    ∃ r, HasDerivAt (fun s => v s y - v s x) r t ∧
      r ≤ (4*M*L)*(v t y - v t x) := by
  obtain ⟨hx',hp⟩ := spatial_max_sign hm.neg hx.neg.space hx.neg.slope
  obtain ⟨hy',hq⟩ := spatial_max_sign hn hy.space hy.slope
  have hx₀ : w x = 0 := neg_eq_zero.mp hx'
  have hw : -2*A*(v t x + v t y) ≤ 4*M*L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hM := (abs_nonneg _).trans hA
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 2))
      ((abs_add_le _ _).trans (add_le_add (hb x) (hb y))) (abs_nonneg _) (by positivity)).trans
        (le_of_eq (by ring))
  refine ⟨_,hy.time.fun_sub hx.time,?_⟩
  rw [hx₀,hy']
  linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hh.le),
    mul_nonpos_of_nonneg_of_nonpos hε.le hp,mul_nonpos_of_nonneg_of_nonpos hε.le hq]

theorem Front.future_order (hp : Front p) (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : Y 0 = p) (ht : 0 < t)
    {x y : ℝ} (hxy : |x| ≤ y) :
    spatialD (scalarN ε Y) t (d+y) ≤ spatialD (scalarN ε Y) t (d+x) := by
  let n := scalarN ε Y
  let v := spatialD n
  let w := fun t x => v t (d+x)
  have hu := h.regular hε
  have hw : OnStrips w := by
    refine ⟨hu.one.cont.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd)).continuousOn (fun _ hp => ⟨hp.1,mem_univ _⟩),?_⟩
    intro a b ha
    obtain ⟨C,hC,hh⟩ := hu.one.bounded a b ha
    exact ⟨C,hC,fun _ hr _ => hh _ hr _⟩
  obtain ⟨hi₀,hi₁⟩ := hp.traces h hε hi
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self))
  have hM := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr ht.le))
  obtain ⟨L,hL,hl⟩ := hi₁.strip_bound hu.one hp.max_slope t
  refine two_point (show 0 ≤ 4*M*L by positivity) ht hw
    (fun _ hr z => (hp.future_pos h hε hi₁ hr.1 _).le) ?_
    (fun a ha _ hδ => h.slope_tail hε ha t hδ) (fun _ hδ => hp.trace_order hi₁ hδ) ?_ hxy
  · intro r hr z
    have hs := (h.equation hε).front_sym hε (continuousOn_const.mul h.field_cont) hp hi₀ hr.1
    have he := slope_symmetric (fun x => (hu.dx _ hr.1 x).differentiableAt) hs z
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    rw [abs_of_nonpos hz]
    exact he
  intro r hr x y hlt hx hy
  have hn := shifted_extrema (g := v r) hy
  have ho : IsLocalMin (v r) (d+x) := by
    have hh := shifted_extrema (g := fun z => -v r z) hx.neg
    filter_upwards [show ∀ᶠ z in 𝓝 (d+x), -v r z ≤ -v r (d+x) from hh] with z hz
    exact neg_le_neg_iff.mp hz
  have hA := hm r (Ioc_subset_Icc_self hr)
  rw [Real.norm_eq_abs] at hA
  have hd := (h.restarts hε).slope_contact hε h.coeff_cont hu hr.1
  exact front_slope_extrema (x := d+x) (y := d+y) (v := v) hε hA (f := n r) (hd (d+x)) (hd (d+y)) (hl _ hr) hlt ho hn


theorem Front.future_shape (hp : Front p) (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : Y 0 = p) (ht : 0 < t) : FrontShapeAt d (scalarN ε Y t) := by
  obtain ⟨h₁,h₂⟩ := hp.traces h hε hi
  have hd := (h.regular hε).contDiff ht
  have hv := hp.future_pos h hε h₂ ht
  have hm := strictMono_of_deriv_pos (f := scalarN ε Y t) hv
  refine ⟨hd.differentiable (by norm_num),hd.continuous_deriv (by norm_num),hv,?_,
    (h.equation hε).front_sym hε (continuousOn_const.mul h.field_cont) hp h₁ ht,
    fun _ _ hxy => hp.future_order h hε hi ht hxy⟩
  intro x
  exact ⟨(h.bounds hε ht _).1.trans_lt (hm (sub_one_lt x)),
    (hm (lt_add_one x)).trans_le (h.bounds hε ht _).2⟩

theorem Front.future (hp : Front p) (hε : 0 < ε) (hη : 0 < η) (ht : 0 ≤ t) :
    Front (evolveD hε hη p t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rwa [evolveD_zero]
  have h := (evolveD_mild hε hη p).prescribed
  exact (hp.future_shape h hε (evolveD_zero _ _ _) ht).front (h.version hε ht)

end PeriodicFronts

