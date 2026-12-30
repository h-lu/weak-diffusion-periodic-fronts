module
public import Solutions.EdgeAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The corrected inverse slope and the temporal fluctuation of the inverse position
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge
open SpaceJet
variable {k M : ℝ}

/-- A single period in physical time. V is the derivative of Q in the
stretched coordinate. The detrended position has time derivative -ε R.
All the bounds in this record will be supplied by the physical orbit. -/
structure Profile (k M : ℝ) where
  T : ℝ
  ε : ℝ
  c : ℝ
  Q : ST
  V : ST
  P : ST
  R : ST
  D : ℝ → ℝ
  A : ℝ → ℝ
  lower : 0 < k
  rate : c ∈ Icc k M
  duration : 0 < T
  upper : T ≤ M
  viscosity : 0 < ε
  small : factor M * ε * T ≤ weight k
  smooth : ContDiff ℝ ∞ (Function.uncurry Q)
  periodic : Function.Periodic Q T
  zero : ∀ t, Q t 0 = 0
  slope : ∀ t x, HasDerivAt (Q t) (V t x) x
  bounds : ∀ t x, V t x ∈ Icc k M
  reciprocal : ∀ t x, P t x = (V t x)⁻¹
  mean : ∀ x, (∫ t in (0:ℝ)..T, P t x) = T*c
  fluctuation : ∀ t x, |P t x-c| ≤ M
  flux : ∀ t x, R t x = deriv (P t) x - 2*tanh x*(P t x-c)
  flux_bound : ∀ t x, |R t x| ≤ M
  primitive : ∀ t, HasDerivAt D (A t) t
  start : D 0 = 0
  stop : D T = 0
  drift : ∀ t ∈ Icc (0:ℝ) T, |D t| ≤ M
  time : ∀ t x, HasDerivAt (fun s => Q s x) (tanh x*A t-ε*R t x) t

namespace Profile
variable (p : Profile k M)

def J (t x : ℝ) := p.P t x - p.c
def U (t x : ℝ) := p.V t x - stretchWeight x * p.D t
def H (t x : ℝ) := p.Q t x - tanh x * p.D t - p.Q 0 x
def G (t x : ℝ) := |p.R t x| + 2*|p.J t x|
def m (x : ℝ) := (∫ t in (0:ℝ)..p.T, p.G t x)/p.T

theorem pos : 0 < p.c := p.lower.trans_le p.rate.1

theorem posV (t x : ℝ) : 0 < p.V t x := p.lower.trans_le (p.bounds t x).1

theorem smoothV : ContDiff ℝ ∞ (Function.uncurry p.V) := by
  have he : dx 1 p.Q = p.V := by
    ext t x
    rw [dx_one,(p.slope t x).deriv]
  rw [← he]
  exact smooth_partial p.smooth

theorem smoothP : ContDiff ℝ ∞ (Function.uncurry p.P) := by
  have he : Function.uncurry p.P = fun z : ℝ × ℝ => (p.V z.1 z.2)⁻¹ :=
    funext fun z => p.reciprocal z.1 z.2
  rw [he]
  exact p.smoothV.inv (fun z => (p.posV z.1 z.2).ne')

theorem smoothR : ContDiff ℝ ∞ (Function.uncurry p.R) := by
  have he : Function.uncurry p.R = fun z : ℝ × ℝ =>
      dx 1 p.P z.1 z.2 - 2*tanh z.2*(p.P z.1 z.2-p.c) := by
    ext z
    rw [Function.uncurry_apply_pair,p.flux,dx_one]
  rw [he]
  exact (smooth_partial p.smoothP).sub ((contDiff_const.mul
    (stretch_smooth.comp contDiff_snd)).mul (p.smoothP.sub contDiff_const))

theorem contD : Continuous p.D :=
  continuous_iff_continuousAt.mpr fun t => (p.primitive t).continuousAt

theorem contJ : Continuous (Function.uncurry p.J) :=
  p.smoothP.continuous.sub continuous_const

theorem contU : Continuous (Function.uncurry p.U) :=
  p.smoothV.continuous.sub ((stretchWeight_smooth.continuous.comp continuous_snd).mul
    (p.contD.comp continuous_fst))

theorem contH : Continuous (Function.uncurry p.H) :=
  (p.smooth.continuous.sub ((stretch_smooth.continuous.comp continuous_snd).mul
    (p.contD.comp continuous_fst))).sub
    (p.smooth.continuous.comp (continuous_const.prodMk continuous_snd))

theorem contG (x : ℝ) : Continuous (fun t => p.G t x) :=
  (p.smoothR.continuous.comp (continuous_id'.prodMk continuous_const)).abs.add
    (continuous_const.mul ((p.contJ.comp (continuous_id'.prodMk continuous_const)).abs))

theorem derivR_cont : Continuous (fun z : ℝ × ℝ => deriv (p.R z.1) z.2) := by
  have he := (smooth_partial p.smoothR).continuous
  change Continuous (fun z : ℝ × ℝ => dx 1 p.R z.1 z.2) at he
  simpa only [dx_one] using he

theorem derivR (t x : ℝ) : HasDerivAt (p.R t) (deriv (p.R t) x) x := by
  have hc : ContDiff ℝ ∞ (p.R t) := p.smoothR.comp (contDiff_const.prodMk contDiff_id)
  exact (hc.differentiable (by simp) x).hasDerivAt

theorem derivP (t x : ℝ) :
    HasDerivAt (p.P t) (p.R t x + 2*tanh x*p.J t x) x := by
  have hc : ContDiff ℝ ∞ (p.P t) := p.smoothP.comp (contDiff_const.prodMk contDiff_id)
  rw [p.flux,J,sub_add_cancel]
  exact (hc.differentiable (by simp) x).hasDerivAt

theorem derivV (t x : ℝ) :
    HasDerivAt (p.V t) (-(p.V t x)^2 * (p.R t x + 2*tanh x*p.J t x)) x := by
  have hv := p.posV t x
  have hp : p.P t x ≠ 0 := by rw [p.reciprocal]; exact inv_ne_zero hv.ne'
  have he : (p.P t)⁻¹ = p.V t := by
    ext z
    rw [Pi.inv_apply,p.reciprocal,inv_inv]
  have hd := (p.derivP t x).inv hp
  rw [he,p.reciprocal] at hd
  exact hd.congr_deriv (by field_simp)

theorem derivU (t x : ℝ) : HasDerivAt (p.U t)
    (-(p.V t x)^2*(p.R t x + 2*tanh x*p.J t x) + 2*tanh x*stretchWeight x*p.D t) x :=
  ((p.derivV t x).fun_sub ((stretchWeight_deriv x).mul_const (p.D t))).congr_deriv
    (by unfold stretchWeight; ring)

theorem derivH (t x : ℝ) : HasDerivAt (p.H t) (p.U t x - p.V 0 x) x :=
  ((p.slope t x).fun_sub ((stretch_deriv x).mul_const (p.D t))).fun_sub (p.slope 0 x)

theorem timeH (t x : ℝ) : HasDerivAt (fun s => p.H s x) (-p.ε*p.R t x) t :=
  (((p.time t x).fun_sub ((p.primitive t).const_mul (tanh x))).sub_const
    (p.Q 0 x)).congr_deriv (by ring)

theorem timeU (t x : ℝ) :
    HasDerivAt (fun s => p.U s x) (-p.ε*deriv (p.R t) x) t := by
  have hd := commute p.smooth p.time 1 t x
  have he (s : ℝ) : deriv (p.Q s) x = p.V s x := (p.slope s x).deriv
  simp only [dx_one,he] at hd
  have hf := (((stretch_deriv x).mul_const (p.A t)).fun_sub
    ((p.derivR t x).const_mul p.ε)).deriv
  refine (hd.fun_sub ((p.primitive t).const_mul (stretchWeight x))).congr_deriv ?_
  rw [hf,stretchWeight]
  ring

theorem H_zero (x : ℝ) : p.H 0 x = 0 := by simp only [H,p.start,mul_zero,sub_zero,sub_self]

theorem U_same (x : ℝ) : p.U p.T x = p.U 0 x := by
  have he := p.periodic 0
  rw [zero_add] at he
  rw [U,U,p.stop,p.start,← (p.slope p.T x).deriv,he,(p.slope 0 x).deriv]

theorem meanJ (x : ℝ) : (∫ t in (0:ℝ)..p.T, p.J t x) = 0 := by
  have h : Continuous (fun t => p.P t x) :=
    p.smoothP.continuous.comp (continuous_id'.prodMk continuous_const)
  unfold J
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,p.mean,sub_self]

theorem meanG (x : ℝ) : (∫ t in (0:ℝ)..p.T, p.G t x) = p.T*p.m x := by
  rw [m,mul_div_cancel₀ _ p.duration.ne']

theorem m_nonneg (x : ℝ) : 0 ≤ p.m x :=
  div_nonneg (intervalIntegral.integral_nonneg p.duration.le fun _ _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))) p.duration.le

theorem H_small (x : ℝ) (ht : t ∈ Icc (0:ℝ) p.T) :
    factor M * |p.H t x| ≤ weight k*p.m x := by
  have hr : Continuous (fun t => p.R t x) :=
    p.smoothR.continuous.comp (continuous_id'.prodMk continuous_const)
  have hi := primitive_bound p.viscosity.le ht (p.H_zero x) hr (p.contG x)
    (fun s => p.timeH s x) (fun u => le_add_of_nonneg_right
      (show 0 ≤ 2*|p.J u x| by positivity))
  rw [p.meanG] at hi
  refine (mul_le_mul_of_nonneg_left hi (factor_pos M).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.small (p.m_nonneg x)

end Profile
end Edge
end PeriodicFronts
