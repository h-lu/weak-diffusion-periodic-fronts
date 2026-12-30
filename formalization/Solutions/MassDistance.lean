module
public import Solutions.PowerHardyBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Difference between inverse hyperbolic distance and scaled pressure content
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def density (f : Shape) (w : ℝ → ℝ) (p x : ℝ) := 1/B x-p*velocity f w x p

def defect (f : Shape) (w : ℝ → ℝ) (p z : ℝ) := distance z-p*content f w p z

theorem inverse_int (hz : z ∈ levels) : IntegrableOn (fun x => 1/B x) (Ico 0 z) := by
  have hc : ContinuousOn (fun x => 1/B x) (Icc 0 z) :=
    continuousOn_const.div B_cont.continuousOn
      (fun _ hx => (B_pos (levels_open (short_closed hz hx))).ne')
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem inverse_total (hz : z ∈ levels) :
    (∫ x in Ico 0 z, 1/B x) = distance z := by
  rw [distance,anchored,intervalIntegral.integral_of_le hz.1,integral_Ico_eq_integral_Ioc]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem density_mem (hx : x ∈ levels) (hp : 0 < p) :
    density f w p x ∈ Icc 0 (p*tariff f) := by
  have hb := B_pos (levels_open hx)
  have ht := mul_le_mul_of_nonneg_left (Sweep.velocity_support hf hw (levels_open hx) hp) hp.le
  have hu := mul_le_mul_of_nonneg_left (vel_bounds hf hw (levels_open hx) hp).2 hp.le
  have he : p*(1/(p*B x)) = 1/B x := by field_simp
  rw [density,tariff]
  rw [mul_sub,he] at ht
  rw [he] at hu
  exact ⟨sub_nonneg.mpr hu,by linarith only [ht]⟩

theorem density_int (hz : z ∈ levels) (hp : 0 < p) :
    IntegrableOn (density f w p) (Ico 0 z) :=
  (inverse_int hz).sub ((vel_int hf hw hp hz).const_mul p)

theorem total (hz : z ∈ levels) (hp : 0 < p) :
    (∫ x in Ico 0 z, density f w p x) = defect f w p z := by
  unfold density
  rw [integral_sub (inverse_int hz) ((vel_int hf hw hp hz).const_mul p),integral_const_mul,
    inverse_total hz,defect,content_pos_side _ _ _ hz.1]

theorem delta (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hp : 0 < p) :
    (∫ t in Ico x y, density f w p t) = defect f w p y-defect f w p x := by
  rw [← total hf hw hy hp,← total hf hw hx hp,ico_split hx.1 hxy (density_int hf hw hy hp),
    add_sub_cancel_left]

theorem monotone (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y)
    (hp : 0 < p) (hpq : p ≤ q) : defect f w p x ≤ defect f w q y := by
  have hi : 0 ≤ ∫ t in Ico x y, density f w p t :=
    setIntegral_nonneg measurableSet_Ico fun t ht =>
      (density_mem hf hw (short hy ⟨hx.1.trans ht.1,ht.2⟩) hp).1
  rw [delta hf hw hx hy hxy hp] at hi
  exact (sub_nonneg.mp hi).trans (sub_le_sub_left (content_price hf hw hp hpq hy) _)

end MassDistance

end PeriodicFronts
