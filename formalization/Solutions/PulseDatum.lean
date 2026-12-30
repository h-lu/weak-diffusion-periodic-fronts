module
public import Solutions.PulseDelay
public import Solutions.Baire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform physical construction of a translated positive mass and a central deficit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {m L r : ℝ} {f : ℝ → ℝ}

def shifted (d L : ℝ) (f : ℝ → ℝ) (z : ℝ) := f (z+(-d+L))

def pulse (d L m : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  m*(shifted d L f z-shifted d 0 f z)

theorem shifted_int (d L : ℝ) : Integrable (shifted d L massBump) := by
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr massBump_int).comp_measurePreserving
    (measurePreserving_add_right volume (-d+L)))

theorem shifted_one (d L : ℝ) : (∫ z, shifted d L massBump z) = 1 :=
  (integral_add_right_eq_self (μ := volume) massBump (-d+L)).trans massBump_unit

theorem shifted_nn (d L z : ℝ) : 0 ≤ shifted d L massBump z :=
  centreBump.nonneg_normed (μ := volume) (z+(-d+L))

theorem pulse_int (d L m : ℝ) : Integrable (pulse d L m massBump) :=
  ((shifted_int d L).sub (shifted_int d 0)).const_mul m

theorem pulse_zero (d L m : ℝ) : (∫ z, pulse d L m massBump z) = 0 := by
  unfold pulse
  rw [integral_const_mul,integral_sub (shifted_int d L) (shifted_int d 0),
    shifted_one,shifted_one,sub_self,mul_zero]

theorem pulse_l1 (d L : ℝ) (hm : 0 < m) :
    (∫ z, |pulse d L m massBump z|) ≤ 2*m := by
  have hi := ((shifted_int d L).add (shifted_int d 0)).const_mul m
  have he := integral_mono (pulse_int d L m).abs hi (fun z => by
    change |pulse d L m massBump z| ≤ m*(shifted d L massBump z+shifted d 0 massBump z)
    rw [pulse,abs_mul,abs_of_pos hm]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hm.le
    rw [abs_of_nonneg (shifted_nn d L z),abs_of_nonneg (shifted_nn d 0 z)])
  simp only [integral_const_mul,integral_add (shifted_int d L) (shifted_int d 0),
    shifted_one,Pi.add_apply] at he
  linarith only [he]

theorem shifted_smooth (hf : ContDiff ℝ ∞ f) (d L : ℝ) : ContDiff ℝ ∞ (shifted d L f) :=
  hf.comp (contDiff_id.add contDiff_const)

theorem pulse_deriv (hf : ContDiff ℝ ∞ f) (d L m : ℝ) :
    deriv (pulse d L m f) = pulse d L m (deriv f) := by
  have hh (a z : ℝ) : HasDerivAt (shifted d a f) (shifted d a (deriv f) z) z := by
    exact ((hf.differentiable (by simp) (z+(-d+a))).hasDerivAt.comp z
      ((hasDerivAt_id' z).add_const (-d+a))).congr_deriv (mul_one _)
  funext z
  exact (((hh L z).fun_sub (hh 0 z)).const_mul m).deriv

theorem pulse_size (hf : MemLp f 2 volume) (d L : ℝ) (hm : 0 < m) :
    Bound₂ (pulse d L m f) (m*(size₂ f+size₂ f)) := by
  have hh : Bound₂ f (size₂ f) := ⟨hf,le_rfl⟩
  have he := ((hh.translate (-d+L)).sub (hh.translate (-d+0))).scale m
  rw [abs_of_pos hm] at he
  exact he

theorem pulse_jet (d L : ℝ) (hm : 0 < m) : CutRegular (pulse d L m massBump) := by
  have hd := smooth_deriv massBump_smooth
  refine ⟨contDiff_const.mul ((shifted_smooth massBump_smooth d L).sub
    (shifted_smooth massBump_smooth d 0)),pulse_int _ _ _,?_,?_,?_⟩
  · exact (pulse_size
      (massBump_smooth.continuous.memLp_of_hasCompactSupport massBump_support) d L hm).1
  · rw [pulse_deriv massBump_smooth]
    exact (pulse_size (hd.continuous.memLp_of_hasCompactSupport massBump_support.deriv) d L hm).1
  rw [pulse_deriv massBump_smooth,pulse_deriv hd]
  exact (pulse_size ((smooth_deriv hd).continuous.memLp_of_hasCompactSupport
    massBump_support.deriv.deriv) d L hm).1

def pulseCost : ℝ := 2 + 2*(size₂ massBump + size₂ (deriv massBump) +
  size₂ (deriv (deriv massBump)))

theorem pulseCost_pos : 0 < pulseCost := by
  unfold pulseCost
  linarith only [size₂_nn massBump,size₂_nn (deriv massBump),
    size₂_nn (deriv (deriv massBump))]

theorem pulse_norm (d L : ℝ) (hm : 0 < m) :
    ‖(pulse_jet d L hm).vector 0‖ ≤ pulseCost*m := by
  refine ((pulse_jet d L hm).norm_bound 0).trans ?_
  have hd := smooth_deriv massBump_smooth
  simp only [abs_zero,add_zero,pulse_deriv massBump_smooth,pulse_deriv hd]
  unfold pulseCost
  linarith only [pulse_l1 d L hm,(pulse_size (massBump_smooth.continuous.memLp_of_hasCompactSupport
    massBump_support) d L hm).2,
    (pulse_size (hd.continuous.memLp_of_hasCompactSupport massBump_support.deriv) d L hm).2,
    (pulse_size ((smooth_deriv hd).continuous.memLp_of_hasCompactSupport
      massBump_support.deriv.deriv) d L hm).2]

theorem available (hn : FullProfile ε Y n) :
    ∃ b : ℝ, 0 < b ∧ ∀ L : ℝ, 4 ≤ L → ∀ m ∈ Ioc (0:ℝ) b, ∀ z : ℝ,
      n 0 z + pulse d L m massBump z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨C,hC⟩ := massBump_support.exists_bound_of_continuous massBump_smooth.continuous
  have hc : 0 < |C|+1 := by positivity
  have hh := (hn.interior 0 (d-2)).1
  refine ⟨n 0 (d-2)/(|C|+1),div_pos hh hc,?_⟩
  intro L hL m hm z
  have hi (a : ℝ) : m * shifted d a massBump z ≤ n 0 (d-2) := by
    refine (mul_le_mul_of_nonneg_left ?_ hm.1.le).trans ((le_div_iff₀ hc).mp hm.2)
    have he := hC (z+(-d+a))
    rw [Real.norm_eq_abs] at he
    exact (le_abs_self _).trans (he.trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨hp,hq⟩ := hn.interior 0 z
  have h₁ := mul_nonneg hm.1.le (shifted_nn d L z)
  have h₂ := mul_nonneg hm.1.le (shifted_nn d 0 z)
  unfold pulse
  rw [mul_sub]
  rcases le_total (d-2) z with hz|hz
  · have he : shifted d L massBump z = 0 :=
      massBump_zero ((by linarith : (2:ℝ) ≤ z+(-d+L)).trans (le_abs_self _))
    rw [he,mul_zero]
    exact ⟨by linarith only [hi 0,(hn.inc 0).monotone hz],by linarith only [hq,h₂]⟩
  have he : shifted d 0 massBump z = 0 :=
    massBump_zero ((by linarith : (2:ℝ) ≤ -(z+(-d+0))).trans (neg_le_abs _))
  rw [he,mul_zero]
  have hv := (hn.inc 0).monotone (show d-2 ≤ d by linarith)
  have hu := (hn.inc 0).monotone hz
  exact ⟨by linarith only [hp,h₁],by linarith only [hi L,hu,hv,hn.half 0]⟩

end Pulse
end PeriodicFronts
