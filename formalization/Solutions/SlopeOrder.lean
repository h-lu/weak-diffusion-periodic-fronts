module
public import Solutions.TwoPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slope ordering from the centred smooth trace
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {x y t b d ε M L : ℝ} {Y : ℝ → D d} {E : ℝ → ℝ} {u : ST}

theorem refD_decreasing : AntitoneOn refD (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) refD_cont.continuousOn
    (fun x _ => (hasDeriv_refD x).differentiableAt.differentiableWithinAt)
  rw [interior_Ici]
  intro x hx
  have hm : StrictMono ref := strictMono_of_deriv_pos (fun z => by
    rw [(hasDeriv_ref z).deriv]
    exact positive_refD z)
  have hh := hm (show 0 < x from hx)
  have hz : ref 0 = 1/2 := by
    have h := ref_sym 0
    rw [neg_zero] at h
    linarith
  rw [(hasDeriv_refD x).deriv,refDD]
  exact mul_nonpos_of_nonneg_of_nonpos (by have := positive_refD x; positivity) (by linarith)

theorem refD_even (x : ℝ) : refD |x| = refD x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,refD,ref_sym,refD]
  ring

theorem UniformTrace.initial_order (h : UniformTrace u (fun z => refD (z-d)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : ℝ, |x| ≤ y → u t (d+y) - u t (d+x) < δ := by
  filter_upwards [h _ (show 0 < δ/3 by positivity)] with t ht
  intro x y hxy
  have hh := refD_decreasing (mem_Ici.mpr (abs_nonneg x))
    (mem_Ici.mpr ((abs_nonneg _).trans hxy)) hxy
  rw [refD_even] at hh
  have hx := (abs_le.mp (ht (d+x))).1
  have hy := (abs_le.mp (ht (d+y))).2
  rw [add_sub_cancel_left] at hx hy
  linarith

theorem shifted_extrema {g : ℝ → ℝ} (h : IsLocalMax (fun z => g (d+z)) x) :
    IsLocalMax g (d+x) := by
  have hf : Tendsto (fun z => z-d) (𝓝 (d+x)) (𝓝 x) := by
    simpa only [add_sub_cancel_left] using (show Tendsto (fun z => z) (𝓝 (d+x)) (𝓝 (d+x)) from tendsto_id).sub_const d
  have hh : ∀ᶠ z in 𝓝 x, g (d+z) ≤ g (d+x) := h
  filter_upwards [hf.eventually hh] with z hz
  simpa only [add_sub_cancel] using hz

private theorem slope_extrema {A : ℝ} (hε : 0 < ε) (hA : |A| ≤ M)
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

theorem Plan.Prescribed.slope_order (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d))) (ht : 0 < t)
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
  obtain ⟨hi₀,hi₁⟩ := h.ref_traces hε hi
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self))
  have hM := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr ht.le))
  obtain ⟨L,hL,hl⟩ := hi₁.strip_bound hu.one (fun _ => refD_abs _) t
  refine two_point (show 0 ≤ 4*M*L by positivity) ht hw
    (fun _ hr z => (h.slope_pos hε hi₁ hr.1 _).le) ?_
    (fun a ha _ hδ => h.slope_tail hε ha t hδ) (fun _ hδ => hi₁.initial_order hδ) ?_ hxy
  · intro r hr z
    have hs := (h.equation hε).symmetric hε (continuousOn_const.mul h.field_cont) hi₀ hr.1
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
  exact slope_extrema (x := d+x) (y := d+y) (v := v) hε hA (f := n r) (hd (d+x)) (hd (d+y)) (hl _ hr) hlt ho hn

end PeriodicFronts
