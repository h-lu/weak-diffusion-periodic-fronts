module
public import Solutions.MixMassTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two endpoint limits at the original exponent
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

def interior (α : ℝ) (g : ℝ → ℝ) (c : ℝ) :=
  ∫ x in Icc (0:ℝ) c, wt α x*|g x|

theorem interior_le (ha : 0 ≤ α) (hg : ContinuousOn g openLevels)
    (hb : b ∈ levels) (hc : c ∈ levels) (hcb : c ≤ b) :
    interior α g c-wt α b*(∫ x in Icc (0:ℝ) c, |g x|) ≤ total α b (fun x => |g x|) := by
  have hh : interior α g c-wt α b*(∫ x in Icc (0:ℝ) c, |g x|) =
      ∫ x in Icc (0:ℝ) c, test α b x*|g x| := by
    unfold interior test
    simp_rw [sub_mul]
    rw [integral_sub (integrable (f := fun x => wt α x*|g x|) hc ((wt_cont α).mul hg.abs))
      ((integrable hc hg.abs).const_mul (wt α b)),integral_const_mul]
  rw [hh]
  apply setIntegral_mono_set (test_int α hb hg.abs)
  · exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx =>
      mul_nonneg (test_nonneg ha hb hx.2) (abs_nonneg _))
  exact Eventually.of_forall (fun _ hx => Icc_subset_Icc_right hcb hx)

theorem wt_vanish (ha : 0 < α) : Tendsto (wt α) (𝓝[<] 1) (𝓝 0) := by
  have h : Continuous (wt α) :=
    (continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr ha.le)
  have he : wt α 1 = 0 := by rw [wt,sub_self,Real.zero_rpow ha.ne']
  simpa only [he] using h.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto

theorem interior_limit (hg : SizeFinite α g) :
    Tendsto (interior α g) (𝓝[<] 1) (𝓝 (mass α g)) := by
  have hi : IntegrableOn (fun x => wt α x*|g x|) (Icc (0:ℝ) 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ico]
    exact hg.1
  have hh := (intervalIntegral.continuousOn_primitive hi 1 (right_mem_Icc.mpr zero_le_one)).tendsto
  have hu := hh.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  unfold interior
  simpa only [mass,levels,wt,integral_Icc_eq_integral_Ioc,
    integral_Ico_eq_integral_Ioc] using hu

variable (R : Envelope α k K) (D₀ : Scales k K) (F : Flow α k K l r)

theorem interior_decay (hc : c ∈ levels) (ht : t ∈ Icc l r) :
    clock R.γ l t * interior α (F.g t) c ≤ factor R D₀*F.budget R.γ t := by
  let A := ∫ x in Icc (0:ℝ) c, |F.g t x|
  have hv : Tendsto (fun b => interior α (F.g t) c - wt α b*A) (𝓝[<] 1)
      (𝓝 (interior α (F.g t) c)) := by
    simpa only [zero_mul,sub_zero] using
      (tendsto_const_nhds (x := interior α (F.g t) c)).sub ((wt_vanish R.low).mul_const A)
  apply le_of_tendsto (hv.const_mul (clock R.γ l t))
  filter_upwards [Ico_mem_nhdsLT hc.2] with b hb
  have hb' : b ∈ levels := ⟨hc.1.trans hb.1,hb.2⟩
  exact (mul_le_mul_of_nonneg_left (interior_le R.low.le (F.slice ht).cont hb' hc hb.1)
    (clock_pos _ _ _).le).trans (truncated R D₀ F hb' ht)

theorem mass_decay (ht : t ∈ Icc l r) :
    clock R.γ l t * mass α (F.g t) ≤ factor R D₀ * F.budget R.γ t := by
  apply le_of_tendsto ((interior_limit (F.slice ht).finite).const_mul (clock R.γ l t))
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with c hc
  exact interior_decay R D₀ F hc ht

end Kato

end Mix

end PeriodicFronts
