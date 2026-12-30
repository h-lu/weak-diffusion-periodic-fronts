module
public import Solutions.PowerHardyWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrated exterior loss under the polynomial test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

def Criterion (d : ℝ) (f : Shape) (w : ℝ → ℝ) (e p t : ℝ) : Prop :=
  ∀ τ m a b k T, Fits (p/e) τ m a b k → 0 ≤ T → Covers d f w e p τ T →
    k*((1+f.z sLow)*e/(p-e)) * (t/2) ≤
      (1-f.z sLow)*m^2 + energy f e p T*(TrialFlow.trial d f w).No^2

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem charge_int (hq : 0 < q) (e p : ℝ) :
    IntegrableOn (charge f w e p q) (Ico (f.z sLow) 1) := by
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left (hf.level low_band).1
  have hu := ((low_int hf).mono_set hi).const_mul p
  have hv := ((weight_int hf hw hq).mono_set hi).const_mul q
  exact (hu.sub hv).const_mul _

theorem charge_total (hq : 0 < q) (e p : ℝ) :
    (∫ x in Ico (f.z sLow) 1, charge f w e p q x) =
      ((1+f.z sLow)*e/(p-e))*(UpperPrice.loss d f w p q/2) := by
  have hz := hf.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hu := ((low_int hf).mono_set hi).const_mul p
  have hv := ((weight_int hf hw hq).mono_set hi).const_mul q
  unfold charge
  rw [integral_const_mul,integral_sub hu hv,integral_const_mul,integral_const_mul,
    UpperPrice.loss,← actual_outside hf,actual_level f hz,mass_level _ _ _ (levels_open hz)]
  ring

variable (hn : Near d)
include hn

theorem criterion (hr : Regular f w) (hq : 0 < q) (hqp : q ≤ p)
    (hl : p ≤ press f w (f.z sLow)) (he : 0 < e) (hp : e < p)
    (ht : ∀ x ∈ levels, e ≤ press f w x)
    (hu : t ≤ UpperPrice.loss d f w p q) : Criterion d f w e p t := by
  intro τ m a b k T h hT hW
  have hz := hf.level low_band
  have hd := sub_pos.mpr hp
  have h₁ : drop f w e p (f.z sLow) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hd.le
  have hh := add_pos_of_pos_of_nonneg one_pos hz.1
  have h₂ : 0 ≤ energy f e p T := div_nonneg hT (mul_nonneg hh.le (sq_nonneg _))
  have ha := joint h hz.2 h₁ (fun x hx => drop_rate hn hf hw hr hx e p)
    (slope_cont hn hf hr e p) (fun x hx => drop_le hp (ht _ (outer_mem hf hx)))
    ((outside_int hn hf hw hr).const_mul (energy f e p T)) (charge_int hf hw hq e p)
    (fun x hx => mul_nonneg h₂ (outside_nonneg hn hf hw hx))
    (fun x hx => weight hn hf hw hp hW hx)
    (fun x hx => charge_bound hf hw hx hq hqp he hp)
  rw [integral_const_mul,← outside_square hn hf hw,charge_total hf hw hq,← mul_assoc] at ha
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu two_pos.le)
    (mul_nonneg h.gain (div_nonneg (mul_nonneg hh.le he.le) hd.le))) ha

end PowerHardy

end PeriodicFronts
