module
public import Solutions.UpperPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the transformed deficit before imposing an exterior norm bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def loss (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q : ℝ) :=
  p * gap d - q * mass f w q (1-f.z sLow)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem offset_cont (b p : ℝ) : ContinuousOn (offset f w b p) levels :=
  continuousOn_const.mul (continuousOn_const.sub ((press_cont hf hw).add continuousOn_const).sqrt)

theorem offset_bound (b p : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ levels, |offset f w b p x| ≤ K := by
  obtain ⟨_,M,_,_,hh⟩ := bracket hf hw
  refine ⟨2*√(p+b)*√(M+b),by positivity,fun x hx => ?_⟩
  rw [offset,change,abs_mul,abs_of_nonneg (show 0 ≤ 2*√(p+b) from by positivity)]
  exact mul_le_mul_of_nonneg_left (bounded_diff
    ⟨sqrt_nonneg _,sqrt_le_sqrt (add_le_add_left (hh _ (hf.level low_band)).2 b)⟩
    ⟨sqrt_nonneg _,sqrt_le_sqrt (add_le_add_left (hh x hx).2 b)⟩) (by positivity)

theorem offset_int (b p : ℝ) : IntegrableOn (offset f w b p) (Ico (f.z sLow) 1) := by
  obtain ⟨K,_,h⟩ := offset_bound hf hw b p
  exact bounded_int ((offset_cont hf hw b p).mono (fun _ hx => outer_mem hf hx))
    (fun _ hx => h _ (outer_mem hf hx))

theorem square_int (b p : ℝ) :
    IntegrableOn (fun x => offset f w b p x ^ 2) (Ico (f.z sLow) 1) := by
  obtain ⟨K,_,h⟩ := offset_bound hf hw b p
  refine bounded_int (C := K^2)
    (((offset_cont hf hw b p).pow 2).mono (fun _ hx => outer_mem hf hx)) ?_
  intro x hx
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _ (outer_mem hf hx)) 2

theorem integrated (hq : 0 < q) (hqp : q ≤ p) (hl : p ≤ press f w (f.z sLow))
    (hb : 0 ≤ b) (hC : 0 < C) (ht : ∀ y ∈ levels, 1/C ≤ press f w y) :
    (1+f.z sLow)*p*loss d f w p q ≤
      2*((∫ x in Ico (f.z sLow) 1, |offset f w b p x|) +
      gamma C b p*(∫ x in Ico (f.z sLow) 1, offset f w b p x^2)) := by
  have hz := hf.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hu := ((low_int hf).mono_set hi).const_mul p
  have hv := ((weight_int hf hw hq).mono_set hi).const_mul q
  have ha := (offset_int hf hw b p).abs
  have hc := (square_int hf hw b p).const_mul (gamma C b p)
  have he := setIntegral_mono_on ((hu.sub hv).const_mul ((1+f.z sLow)*p))
    (ha.add hc) measurableSet_Ico (fun _ hx => point hf hw hx hq hqp hl hb hC (ht _ (hi hx)))
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_const_mul,integral_sub hu hv,integral_const_mul,integral_const_mul,
    integral_add ha hc,integral_const_mul] at he
  rw [loss,← actual_outside hf,actual_level f hz,mass_level _ _ _ (levels_open hz)]
  linarith only [he]

end UpperPrice

end PeriodicFronts
