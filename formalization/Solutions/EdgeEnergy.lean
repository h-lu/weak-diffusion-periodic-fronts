module
public import Solutions.EdgeProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotonicity of the integrated spatial flux over an actual period
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Edge.Profile
variable {k M s : ℝ} (p : Profile k M)

def energy (s t x : ℝ) :=
  p.U t x*p.R t x + factor M*(p.H t x*p.J t x) +
    s*(p.c*p.Q t x-x) - penalty M*tanh x

def energyDx (s t x : ℝ) :=
  (-(p.V t x)^2*(p.R t x+2*tanh x*p.J t x)+2*tanh x*stretchWeight x*p.D t)*p.R t x +
    p.U t x*deriv (p.R t) x +
    factor M*((p.U t x-p.V 0 x)*p.J t x+p.H t x*(p.R t x+2*tanh x*p.J t x)) +
    s*(p.c*p.V t x-1) - penalty M*stretchWeight x

theorem energy_deriv (s t x : ℝ) : HasDerivAt (p.energy s t) (p.energyDx s t x) x :=
  ((((p.derivU t x).fun_mul (p.derivR t x)).fun_add
    (((p.derivH t x).fun_mul ((p.derivP t x).sub_const p.c)).const_mul (factor M))).fun_add
      ((((p.slope t x).const_mul p.c).fun_sub (hasDerivAt_id' x)).const_mul s)).fun_sub
    ((stretch_deriv x).const_mul (penalty M))

theorem energy_cont (s : ℝ) : Continuous (Function.uncurry (p.energy s)) :=
  (((p.contU.mul p.smoothR.continuous).add
    (continuous_const.mul (p.contH.mul p.contJ))).add
    (continuous_const.mul ((continuous_const.mul p.smooth.continuous).sub continuous_snd))).sub
    (continuous_const.mul (stretch_smooth.continuous.comp continuous_snd))

theorem energyDx_cont (s : ℝ) : Continuous (Function.uncurry (p.energyDx s)) := by
  have hv := p.smoothV.continuous
  have hq := p.smoothR.continuous
  have hy : Continuous (fun z : ℝ × ℝ => tanh z.2) :=
    stretch_smooth.continuous.comp continuous_snd
  have hb : Continuous (fun z : ℝ × ℝ => stretchWeight z.2) :=
    stretchWeight_smooth.continuous.comp continuous_snd
  have h₀ : Continuous (fun z : ℝ × ℝ => p.V 0 z.2) :=
    hv.comp (continuous_const.prodMk continuous_snd)
  have hr : Continuous (fun z : ℝ × ℝ => p.R z.1 z.2+2*tanh z.2*p.J z.1 z.2) :=
    hq.add ((continuous_const.mul hy).mul p.contJ)
  have hm : Continuous (fun z : ℝ × ℝ => 2*tanh z.2*stretchWeight z.2*p.D z.1) :=
    ((continuous_const.mul hy).mul hb).mul (p.contD.comp continuous_fst)
  exact (((((((hv.pow 2).neg.mul hr).add hm).mul hq).add
    (p.contU.mul p.derivR_cont)).add
      (continuous_const.mul (((p.contU.sub h₀).mul p.contJ).add (p.contH.mul hr)))).add
        (continuous_const.mul ((continuous_const.mul hv).sub continuous_const))).sub
          (continuous_const.mul hb)

theorem timeSlice {f : ST} (hf : Continuous (Function.uncurry f)) (x : ℝ) :
    Continuous (fun t => f t x) :=
  hf.comp (continuous_id'.prodMk (continuous_const (y := x)))

theorem energy_mean (hs : |s| ≤ 1) (x : ℝ) :
    (∫ t in (0:ℝ)..p.T, p.energyDx s t x) ≤ 0 := by
  have hur : Continuous (fun t => p.U t x) :=
    timeSlice p.contU x
  have hrr : Continuous (fun t => deriv (p.R t) x) :=
    p.derivR_cont.comp (continuous_id'.prodMk (continuous_const (y := x)))
  have hh := square_cancel (h := fun t => p.U t x) p.viscosity (p.U_same x)
    hrr (fun t => p.timeU t x)
  have hj : Continuous (fun t => p.J t x) :=
    timeSlice p.contJ x
  have he : Continuous (fun t => p.energyDx s t x) :=
    timeSlice (p.energyDx_cont s) x
  refine zero_mean_upper (a := (factor M-s)/p.c-factor M*p.V 0 x) (c := weight k*p.m x)
    p.duration.le he (hur.mul hrr) hj (p.contG x) hh (p.meanJ x) (p.meanG x) ?_
  intro t ht
  have hp : p.V t x * (p.J t x + p.c) = 1 := by
    rw [J,sub_add_cancel,p.reciprocal,mul_inv_cancel₀ (p.posV t x).ne']
  exact energy_bound (j := p.J t x) (r := p.R t x) (b := stretchWeight x) p.lower (p.pos.trans_le p.rate.2) (p.bounds t x) p.rate hs
    (abs_tanh_lt_one x).le (B_pos (stretch_mem x)).le (p.drift t ht)
    (p.flux_bound t x) (show |p.J t x| ≤ M from p.fluctuation t x)
    hp (p.m_nonneg x) (p.H_small x ht) (p.V 0 x) (deriv (p.R t) x)

theorem energy_period (hs : |s| ≤ 1) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..p.T, p.energy s t x) ≤ ∫ t in (0:ℝ)..p.T, p.energy s t 0 :=
  period_decreases p.duration.le hx (p.energy_cont s) (p.energyDx_cont s)
    (p.energy_deriv s) (p.energy_mean hs)

end Edge.Profile
end PeriodicFronts
