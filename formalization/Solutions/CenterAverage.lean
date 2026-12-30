module
public import Solutions.CenterDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact barycenter of the actual pressure from the optimized mass identity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def totalMass (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  ∫ x in levels, density d f w x

def weight (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  density d f w x / totalMass d f w

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem mass_pos : 0 < totalMass d f w :=
  Reset.Law.level_pos (density_int hn hf hw) (fun _ hx => density_pos hn hf hw hx)

theorem weight_pos (hx : x ∈ levels) : 0 < weight d f w x :=
  div_pos (density_pos hn hf hw hx) (mass_pos hn hf hw)

theorem weight_cont : ContinuousOn (weight d f w) levels :=
  (density_cont hn hf hw).div_const _

theorem weight_int : IntegrableOn (weight d f w) levels :=
  (density_int hn hf hw).div_const _

theorem weight_bounded : ∃ C, 0 < C ∧ ∀ x ∈ levels, |weight d f w x| ≤ C := by
  obtain ⟨C,hC,he⟩ := density_bounded hn hf hw
  have hp := mass_pos hn hf hw
  refine ⟨_,div_pos hC hp,fun x hx => ?_⟩
  rw [weight,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (he _ hx) hp.le

theorem weight_one : (∫ x in levels, weight d f w x) = 1 := by
  simp only [weight,integral_div]
  exact div_self (mass_pos hn hf hw).ne'

theorem center_point (hx : x ∈ levels) :
    weight d f w x * (press f w x - center d f w) =
      center d f w / totalMass d f w * integrand d f w x (center d f w) := by
  have he := speed_secant hf hw hn hx
  rw [weight,density,div_mul_eq_mul_div,mul_assoc,he,integrand,comparison]
  ring

theorem centered_zero :
    (∫ x in levels, weight d f w x * (press f w x - center d f w)) = 0 := by
  have he := opt_center hn hf hw
  rw [opt_integral hn hf hw (center_pos hn hf hw) (right_mem_Icc.mpr zero_le_one)] at he
  rw [levels,setIntegral_congr_fun measurableSet_Ico (show EqOn _ (fun x =>
      center d f w / totalMass d f w * integrand d f w x (center d f w)) levels from
    fun _ hx => center_point hn hf hw hx),integral_const_mul]
  rw [he,mul_zero]

theorem weighted_int (a : ℝ) :
    IntegrableOn (fun x => weight d f w x * (press f w x - a)) levels := by
  obtain ⟨u,b,_,_,h⟩ := bracket hf hw
  refine (weight_int hn hf hw).mul_bdd (c := b+|a|) (.sub ((press_cont hf hw).aestronglyMeasurable
    measurableSet_Ico) aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add ((abs_of_pos (press_pos hf hw hx)).trans_le
    (h _ hx).2) le_rfl)

theorem barycenter (a : ℝ) :
    (∫ x in levels, weight d f w x * (press f w x - a)) = center d f w - a := by
  have hi := weighted_int hn hf hw (center d f w)
  have hj := (weight_int hn hf hw).mul_const (center d f w - a)
  have he (x : ℝ) : weight d f w x * (press f w x - a) =
      weight d f w x * (press f w x - center d f w) + weight d f w x * (center d f w - a) := by ring
  simp_rw [he]
  rw [integral_add hi hj,centered_zero hn hf hw,integral_mul_const,weight_one hn hf hw,
    zero_add,one_mul]

end CenterLaw

end PeriodicFronts
