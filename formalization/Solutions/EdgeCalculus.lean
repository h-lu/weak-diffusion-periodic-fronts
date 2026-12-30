module
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import ProofInterfaces.Linear

/-!
# Finite rectangle inequalities for periodic inverse positions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
variable {T L u v c a m : ℝ} {f g h j r : ℝ → ℝ} {e w : ST}

/-- Interchange the spatial and temporal integrations on a finite rectangle.
The spatial endpoint L is arbitrary. -/
theorem period_decreases (ht : 0 ≤ T) (hl : 0 ≤ L)
    (he : Continuous (Function.uncurry e)) (hw : Continuous (Function.uncurry w))
    (hd : ∀ t x, HasDerivAt (e t) (w t x) x)
    (hb : ∀ x, (∫ t in (0:ℝ)..T, w t x) ≤ 0) :
    (∫ t in (0:ℝ)..T, e t L) ≤ ∫ t in (0:ℝ)..T, e t 0 := by
  have hi : Integrable (Function.uncurry w)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 L))) := by
    rw [Measure.prod_restrict]
    exact (hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hc (x : ℝ) : Continuous (fun t => e t x) :=
    he.comp (continuous_id'.prodMk continuous_const)
  have hf (t : ℝ) : (∫ x in Ioc (0:ℝ) L, w t x) = e t L - e t 0 := by
    rw [← intervalIntegral.integral_of_le hl]
    have h' : Continuous (w t) := hw.comp (continuous_const.prodMk continuous_id')
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd t x)
      (h'.intervalIntegrable _ _)
  have h' := intervalIntegral.integral_nonneg (μ := volume) hl
    (f := fun x => -(∫ t in (0:ℝ)..T, w t x)) (fun x _ => neg_nonneg.mpr (hb x))
  rw [intervalIntegral.integral_neg,neg_nonneg,intervalIntegral.integral_of_le hl] at h'
  simp only [intervalIntegral.integral_of_le ht] at h'
  rw [← integral_integral_swap hi] at h'
  simp_rw [hf] at h'
  rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_sub
    ((hc L).intervalIntegrable _ _) ((hc 0).intervalIntegrable _ _),sub_nonpos] at h'
  exact h'

theorem period_sandwich (ht : 0 < T) (hf : Continuous f) (hg : Continuous g)
    (h : (∫ t in (0:ℝ)..T, f t) ≤ ∫ t in (0:ℝ)..T, g t)
    (hu : ∀ t ∈ Icc (0:ℝ) T, u ≤ f t) (hv : ∀ t ∈ Icc (0:ℝ) T, g t ≤ v) :
    u ≤ v := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) ht.le
    ((continuous_const (y := u)).intervalIntegrable _ _) (hf.intervalIntegrable _ _) hu
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (hg.intervalIntegrable _ _) ((continuous_const (y := v)).intervalIntegrable _ _) hv
  apply le_of_mul_le_mul_left _ ht
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using h₁.trans (h.trans h₂)

theorem period_range (ht : 0 < T) (hf : Continuous f)
    (he : (∫ t in (0:ℝ)..T, f t) = T*c) (h : ∀ t, f t ∈ Icc u v) : c ∈ Icc u v := by
  have hm : (∫ _t in (0:ℝ)..T, c) = T*c := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact ⟨period_sandwich ht hf continuous_const (he.trans hm.symm).le
    (fun t _ => (h t).1) (fun _ _ => le_rfl),
    period_sandwich ht continuous_const hf (hm.trans he.symm).le
      (fun _ _ => le_rfl) (fun t _ => (h t).2)⟩

/-- A time primitive with zero starting value is controlled by the integral
over the full period, regardless of the phase at which it is evaluated. -/
theorem primitive_bound (hε : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) T)
    (hh : h 0 = 0) (hr : Continuous r) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt h (-ε*r t) t) (hb : ∀ t, |r t| ≤ g t) :
    |h t| ≤ ε * ∫ s in (0:ℝ)..T, g s := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
    (fun s _ => hd s) ((hr.intervalIntegrable _ _).const_mul (-ε))
  rw [hh,sub_zero,intervalIntegral.integral_const_mul] at he
  rw [← he,abs_mul,abs_neg,abs_of_nonneg hε]
  apply mul_le_mul_of_nonneg_left _ hε
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  refine le_trans (intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
    (Eventually.of_forall fun s => abs_nonneg (r s)) (hr.abs.intervalIntegrable _ _)) ?_
  exact intervalIntegral.integral_mono_on (ht.1.trans ht.2) (hr.abs.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun s _ => hb s)

/-- Cancellation of the product of the corrected slope and the flux derivative. -/
theorem square_cancel (hε : 0 < ε) (hh : h T = h 0) (hr : Continuous r)
    (hd : ∀ t, HasDerivAt h (-ε*r t) t) :
    (∫ t in (0:ℝ)..T, h t * r t) = 0 := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₁ (t : ℝ) : HasDerivAt (fun s => h s ^ 2) ((-2*ε) * (h t * r t)) t :=
    ((hd t).pow 2).congr_deriv (by norm_num; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun t _ => h₁ t) (((hc.mul hr).intervalIntegrable _ _).const_mul (-2*ε))
  rw [hh,sub_self,intervalIntegral.integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hε.ne')

theorem zero_mean_upper (ht : 0 ≤ T) (hf : Continuous f) (hh : Continuous h)
    (hj : Continuous j) (hg : Continuous g)
    (hz : (∫ t in (0:ℝ)..T, h t) = 0) (hjz : (∫ t in (0:ℝ)..T, j t) = 0)
    (hm : (∫ t in (0:ℝ)..T, g t) = T*m)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t ≤ h t + a*j t + c*(m-g t)) :
    (∫ t in (0:ℝ)..T, f t) ≤ 0 := by
  have h₁ := hh.intervalIntegrable (μ := volume) 0 T
  have h₂ := (hj.intervalIntegrable (μ := volume) 0 T).const_mul a
  have h₃ := ((intervalIntegrable_const (c := m)).sub
    (hg.intervalIntegrable (μ := volume) 0 T)).const_mul c
  have hi := intervalIntegral.integral_mono_on ht (hf.intervalIntegrable _ _)
    ((h₁.add h₂).add h₃) hp
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,hm,hz,hjz] at hi
  simpa only [mul_zero,sub_self,add_zero] using hi

end Edge
end PeriodicFronts
