module
public import Solutions.GeometricDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The mass of the shell between trial crossings
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem shell (hp : 0 < p) (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    (1 + (1/4-p*tariff f)*((1-x)+(1-y)))*(y-x) ≤
      p * (mass f w p (1-x)-mass f w p (1-y)) := by
  have hu : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have hv : Ico x y ⊆ Ico x 1 := Ico_subset_Ico_right hy.2.le
  have hi := (weight_int hf hw hp).mono_set hu
  have ha := integrableOn_const (μ := volume) (s := Ico x y)
    (C := (1:ℝ)) measure_Ico_lt_top.ne
  have hb := ((linear_int.mono_set hu).mono_set hv).const_mul (1/2-2*p*tariff f)
  have he := setIntegral_mono_on (ha.add hb) ((hi.mono_set hv).const_mul (2*p))
    measurableSet_Ico (fun _ ht => LowerPrice.shell_floor hf hw (hu (hv ht)) hp)
  simp only [Pi.add_apply] at he
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hxy),smul_eq_mul] at he
  have hl := linear_integral hx
  rw [ico_split hxy hy.2.le (linear_int.mono_set hu),linear_integral hy] at hl
  rw [mass_level f w p (levels_open hx),mass_level f w p (levels_open hy),ico_split hxy hy.2.le hi]
  linarith only [he,hl,congrArg ((1/2-2*p*tariff f)*·) hl]

theorem shell_both (hp : 0 < p) (he : p ≤ q) (hx : x ∈ levels) (hy : y ∈ levels)
    (hxy : x ≤ y) (ht : t ≤ 1 + (1/4-p*tariff f)*((1-x)+(1-y))) :
    t*(y-x) ≤ p*mass f w p (1-x) - q*mass f w q (1-y) := by
  linarith only [scaled_mass_anti hf hw hy hp he, shell hf hw hp hx hy hxy,
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)]

end GeometricLoss

end PeriodicFronts
