module
public import Solutions.FarCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The zero-mass cutoff error in the strong norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
set_option autoImplicit false
variable {f : ℝ → ℝ}

def cutMass (f : ℝ → ℝ) (i : ℕ) := ∫ z, farCut i z * f z

def cutError (f : ℝ → ℝ) (i : ℕ) (z : ℝ) :=
  farCut i z * f z - cutMass f i * massBump z

theorem cutError_smooth (hf : ContDiff ℝ ∞ f) (i : ℕ) : ContDiff ℝ ∞ (cutError f i) :=
  ((farCut_smooth i).mul hf).sub (contDiff_const.mul massBump_smooth)

theorem cutMass_zero (hf : Continuous f) (hi : Integrable f) :
    Tendsto (cutMass f) atTop (𝓝 0) :=
  (farCut_vanish.mul hf (memLp_one_iff_integrable.mpr hi)).tendsto_integral

theorem cutError_mass (hf : Continuous f) (hi : Integrable f) (i : ℕ) :
    (∫ z, cutError f i z) = 0 := by
  have he := memLp_one_iff_integrable.mp
    ((farCut_vanish.mul hf (memLp_one_iff_integrable.mpr hi)).mem i)
  unfold cutError
  rw [integral_sub he (massBump_int.const_mul _),integral_const_mul,
    massBump_unit,mul_one,cutMass,sub_self]

theorem cutError_zero (hf : Continuous f) (hi : Integrable f) : VanishLp 1 (cutError f) :=
  (farCut_vanish.mul hf (memLp_one_iff_integrable.mpr hi)).sub
    ((VanishFactor.const (cutMass_zero hf hi)).mul massBump_smooth.continuous
      (memLp_one_iff_integrable.mpr massBump_int))

theorem cutError_d (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    deriv (cutError f i) = fun z => deriv (farCut i) z * f z + farCut i z * deriv f z -
      cutMass f i * deriv massBump z := by
  funext z
  have hd := ((farCut_smooth i).differentiable (by simp) z).hasDerivAt
  exact ((hd.fun_mul (hf.differentiable (by simp) z).hasDerivAt).fun_sub
    ((massBump_smooth.differentiable (by simp) z).hasDerivAt.const_mul (cutMass f i))).deriv

theorem cutError_dd (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    deriv (deriv (cutError f i)) = fun z =>
      (deriv (deriv (farCut i)) z * f z + deriv (farCut i) z * deriv f z) +
      (deriv (farCut i) z * deriv f z + farCut i z * deriv (deriv f) z) -
        cutMass f i * deriv (deriv massBump) z := by
  rw [cutError_d hf]
  funext z
  have h₁ := ((farCut_smooth i).differentiable (by simp) z).hasDerivAt
  have h₂ := ((smooth_deriv (farCut_smooth i)).differentiable (by simp) z).hasDerivAt
  have hd := (hf.differentiable (by simp) z).hasDerivAt
  have hd' := ((smooth_deriv hf).differentiable (by simp) z).hasDerivAt
  have hb := ((smooth_deriv massBump_smooth).differentiable (by simp) z).hasDerivAt
  exact (((h₂.fun_mul hd).fun_add (h₁.fun_mul hd')).fun_sub
    (hb.const_mul (cutMass f i))).deriv

structure CutRegular (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  integrable : Integrable f
  zero : MemLp f 2 volume
  one : MemLp (deriv f) 2 volume
  two : MemLp (deriv (deriv f)) 2 volume

theorem CutRegular.d (h : CutRegular f) :
    VanishLp 2 (fun i => deriv (cutError f i)) := by
  simp_rw [cutError_d h.smooth]
  have hb := (smooth_deriv massBump_smooth).continuous
  exact ((farCut_d_vanish.mul h.smooth.continuous h.zero).plus
    (farCut_vanish.mul (smooth_deriv h.smooth).continuous h.one)).sub
      ((VanishFactor.const (cutMass_zero h.smooth.continuous h.integrable)).mul hb
        (hb.memLp_of_hasCompactSupport massBump_support.deriv))

theorem CutRegular.dd (h : CutRegular f) :
    VanishLp 2 (fun i => deriv (deriv (cutError f i))) := by
  simp_rw [cutError_dd h.smooth]
  have hb := (smooth_deriv (smooth_deriv massBump_smooth)).continuous
  have hi := farCut_d_vanish.mul (smooth_deriv h.smooth).continuous h.one
  exact (((farCut_dd_vanish.mul h.smooth.continuous h.zero).plus hi).plus
    (hi.plus (farCut_vanish.mul (smooth_deriv (smooth_deriv h.smooth)).continuous h.two))).sub
      ((VanishFactor.const (cutMass_zero h.smooth.continuous h.integrable)).mul hb
        (hb.memLp_of_hasCompactSupport massBump_support.deriv.deriv))


theorem small_mass_correction {n : ℝ → ℝ} (hn : Continuous n)
    (hn' : ∀ z, 0 < n z ∧ n z < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ → ∀ z,
      0 < n z - c * massBump z ∧ n z - c * massBump z < 1 := by
  let g (z : ℝ) := min (n z) (1 - n z)
  have hg : Continuous g := hn.min (continuous_const.sub hn)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (-2:ℝ) ≤ 2 by norm_num)) hg.continuousOn
  obtain ⟨C,hC⟩ := massBump_support.exists_bound_of_continuous massBump_smooth.continuous
  have hC' : 0 < C+1 := by linarith [norm_nonneg (massBump 0),hC 0]
  have hp : 0 < g a := lt_min (hn' a).1 (sub_pos.mpr (hn' a).2)
  refine ⟨g a/(C+1),div_pos hp hC',fun c hc z => ?_⟩
  rcases le_or_gt 2 |z| with hz|hz
  · simpa only [massBump_zero hz,mul_zero,sub_zero] using hn' z
  have he : |c * massBump z| < g z := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((hC z).trans (le_add_of_nonneg_right zero_le_one))
      (abs_nonneg _)).trans_lt (((lt_div_iff₀ hC').mp hc).trans_le (ha (abs_le.mp hz.le)))
  have hx := lt_min_iff.mp he
  exact ⟨sub_pos.mpr ((le_abs_self _).trans_lt hx.1),
    by linarith only [hx.2,neg_le_abs (c*massBump z)]⟩

theorem cutError_interior {n r : ℝ → ℝ} (hn : Continuous n)
    (hn' : ∀ z, 0 < n z ∧ n z < 1) (hr : ∀ z, 0 < r z ∧ r z < 1)
    (hf : f = fun z => r z - n z) (hc : Continuous f) (hi : Integrable f) :
    ∀ᶠ i in atTop, ∀ z, 0 < n z + cutError f i z ∧ n z + cutError f i z < 1 := by
  obtain ⟨δ,hδ,hd⟩ := small_mass_correction hn hn'
  filter_upwards [((cutMass_zero hc hi).abs.eventually_lt_const
    (show |(0:ℝ)| < δ by rwa [abs_zero])),eventually_ge_atTop 1] with i hi' hi₁
  intro z
  unfold cutError
  rcases le_or_gt |z| 2 with hz|hz
  · rw [farCut_zero _ (hz.trans (by linarith [show (1:ℝ) ≤ i from Nat.one_le_cast.mpr hi₁])),
      zero_mul,zero_sub,← sub_eq_add_neg]
    exact hd _ hi' z
  rw [massBump_zero hz.le,mul_zero,sub_zero,hf]
  have hb := farCut_range i z
  have h₁ := hn' z
  have h₂ := hr z
  have hi₂ := (convex_Ioo (0:ℝ) 1) (show n z ∈ Ioo 0 1 from h₁)
    (show r z ∈ Ioo 0 1 from h₂) (sub_nonneg.mpr hb.2) hb.1 (sub_add_cancel 1 _)
  rw [smul_eq_mul,smul_eq_mul,show (1-farCut i z)*n z + farCut i z*r z =
    n z + farCut i z*(r z - n z) by ring] at hi₂
  exact hi₂

end PeriodicFronts
