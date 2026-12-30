module
public import Solutions.UniformTrace
public import Solutions.SlopeEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spatial Lipschitz control at zero and convergence of slopes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε t L K M T B : ℝ} {E f g : ℝ → ℝ} {u : ST} {Y : ℝ → D d}

namespace Plan.Prescribed

theorem initial_lip (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] f) (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (hK : 0 ≤ K) (hl : ∀ x y, |f y - f x| ≤ K * |y-x|)
    (hL : 0 ≤ L) (hA : ∀ r ∈ Ioc 0 T, |coeff Y r| ≤ L)
    (hs : 2*heatCost ε*L * √T ≤ 1/2) (ht : t ∈ Ioc 0 T) (x y : ℝ) :
    |scalarN ε Y t y - scalarN ε Y t x| ≤ 2*K * |y-x| := by
  let w := scalarN ε Y
  let F := fun p : ℝ × ℝ => |w p.1 (y-p.2) - w p.1 (x-p.2)|
  let S := Ioc 0 T ×ˢ (univ : Set ℝ)
  have h₁ : ∀ p ∈ S, F p ≤ 1 := by
    rintro ⟨r,z⟩ hp
    have hr : r ∈ Ioc 0 T := hp.1
    have hx := h.bounds hε hr.1 (x-z)
    have hy := h.bounds hε hr.1 (y-z)
    dsimp only [F,w]
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have h₂ : ∀ C : ℝ, 0 ≤ C → (∀ p ∈ S, F p ≤ C) → ∀ p ∈ S,
      F p ≤ K * |y-x| + C/2 := by
    rintro C hC hc ⟨r,z⟩ hp
    have hr : r ∈ Ioc 0 T := hp.1
    have hsub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hr.2
    have hd := h.drift_increment hε hr.1 (fun _ hr => hA _ (hsub hr)) (x-z) (y-z)
      (K := C) (fun s hs v => by
        have hh := hc (s,z+v) ⟨hsub hs,mem_univ _⟩
        simpa only [F,w,← sub_sub] using hh)
    have hg := sweep_increment (heat_int hε hr.1) hf hb (x := x-z) (y := y-z)
      (D := K * |y-x|) (fun v => by simpa using hl (x-z-v) (y-z-v))
    rw [heat_norm hε hr.1,one_mul] at hg
    dsimp only [F,w]
    rw [scalarN_formula hi,scalarN_formula hi,add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add hg (hd.trans ?_))
    have := heatCost_pos hε
    have hh := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr.2)
      (show 0 ≤ 2*heatCost ε*L by positivity)).trans hs
    linarith only [mul_le_mul_of_nonneg_right hh hC]
  have hh := sup_absorb h₁ h₂ (by positivity) (t,0) ⟨ht,mem_univ _⟩
  simpa only [F,w,sub_zero,mul_assoc] using hh

theorem slope_trace (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] f) (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hb : ∀ x, |f x| ≤ M) (hd' : ∀ x, |g x| ≤ K)
    (hl : ∀ x y, |g y - g x| ≤ B * |y-x|) :
    UniformTrace (spatialD (scalarN ε Y)) g := by
  have hf := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hK := (abs_nonneg _).trans (hd' 0)
  have hc : ContinuousOn (coeff Y) (Ici 0) :=
    continuousOn_const.mul ((continuous_field d).comp_continuousOn h.1)
  obtain ⟨L,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono
    (show Icc 0 1 ⊆ Ici 0 from Icc_subset_Ici_self))
  have hL := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨T,hT,hT',hs⟩ := short_sqrt (2*heatCost ε*L) zero_lt_one
  have hA : ∀ r ∈ Ioc 0 T, |coeff Y r| ≤ L := fun r hr => by
    rw [← Real.norm_eq_abs]
    exact hm r ⟨hr.1.le,hr.2.trans hT'⟩
  have hw := fun {r : ℝ} (hr : r ∈ Ioc 0 T) =>
    h.initial_lip hε hi hf hb hK (slope_bound hd hd') hL hA hs hr
  apply UniformTrace.of_error (heat_uniform_trace hε hg hd' hl)
  intro δ hδ
  have h₀ : Continuous (fun t => heatCost ε * (2*√t) * (L*(2*K))) := by fun_prop
  have h₁ := (h₀.tendsto 0).eventually_lt_const
    (show heatCost ε * (2*√(0:ℝ)) * (L*(2*K)) < δ by simpa using hδ)
  filter_upwards [Ioo_mem_nhdsGT hT,h₁.filter_mono nhdsWithin_le_nhds] with t ht ht'
  intro x
  let w := fun y => scalarN ε Y t y - sweep (kernel ε t) f y
  have he : ∀ y, w y = drift ε (ambientPath Y) t y := by
    intro y
    unfold w
    rw [scalarN_formula hi,add_sub_cancel_left]
  have hu : ∀ x y, |w y - w x| ≤ heatCost ε * (2*√t) * (L*(2*K)) * |y-x| := by
    intro x y
    rw [he,he,mul_assoc _ (L*(2*K)),mul_assoc L]
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2.le
    exact h.drift_increment hε ht.1 (fun _ hr => hA _ (hsub hr)) x y
      (fun r hr z => by simpa using hw (hsub hr) (x-z) (y-z))
  have hp := heatCost_pos hε
  exact (derivative_bound (by positivity) hu
    (((h.regular hε).dx t ht.1 x).fun_sub
      (sweep_deriv_right (heat_int hε ht.1) hd hg hb hd' x))).trans ht'.le

end Plan.Prescribed

theorem ref_shift_deriv (d x : ℝ) :
    HasDerivAt (fun z => ref (z-d)) (refD (x-d)) x :=
  (hasDeriv_ref _).comp_sub_const _ _

theorem ref_shiftD_deriv (d x : ℝ) :
    HasDerivAt (fun z => refD (z-d)) (refDD (x-d)) x :=
  (hasDeriv_refD _).comp_sub_const _ _

theorem Plan.Prescribed.ref_traces (h : Prescribed ε E Y) (hε : 0 < ε)
    (hi : density (Y 0) =ᵐ[volume] (fun z => ref (z-d))) :
    UniformTrace (scalarN ε Y) (fun z => ref (z-d)) ∧
    UniformTrace (spatialD (scalarN ε Y)) (fun z => refD (z-d)) :=
  ⟨h.uniform_trace hε hi (ref_cont.comp (continuous_id'.sub continuous_const))
    (fun _ => ref_abs _) (slope_bound (ref_shift_deriv d) (fun _ => refD_abs _)),
    h.slope_trace hε hi (ref_shift_deriv d) (refD_cont.comp (continuous_id'.sub continuous_const))
      (fun _ => ref_abs _) (fun _ => refD_abs _)
      (slope_bound (ref_shiftD_deriv d) (fun _ => refDD_abs _))⟩

end PeriodicFronts
