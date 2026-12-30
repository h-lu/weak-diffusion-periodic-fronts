module
public import Solutions.TrialSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact zero set and a time independent upper bound for the moving entropy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


theorem H_zero (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    (trial d f w).H = 0 ↔ ∀ y ∈ levels, (trial d f w).h y = (trial d f w).c := by
  constructor
  · intro he
    have hm : 0 ≤ᵐ[volume.restrict levels] (trial d f w).energy :=
      (ae_restrict_mem measurableSet_Ico).mono (fun _ hy => energy_nonneg hn hf hw hy)
    have ha := (integral_eq_zero_iff_of_nonneg_ae hm (energy_int hn hf hw)).mp he
    have hz := Measure.eqOn_Ico_of_ae_eq volume ha (energy_cont hn hf hw) continuousOn_const
    exact fun _ hy => (energy_zero hn hf hw hy).mp (hz hy)
  intro h
  have he : EqOn (trial d f w).energy (fun _ => 0) levels :=
    fun _ hy => (energy_zero hn hf hw hy).mpr (h _ hy)
  rw [Trial.H,levels,setIntegral_congr_fun measurableSet_Ico he,integral_zero]

theorem H_constant (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    (trial d f w).H = 0 ↔ ∃ p, ∀ y ∈ levels, press f w y = p := by
  rw [H_zero hn hf hw]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨p,h⟩
  have hp := (press_pos hf hw zero_level).trans_eq (h _ zero_level)
  have he := (center_in hn hf hw hp hp
    (fun _ hy => ⟨(h _ hy).ge,(h _ hy).le⟩)).1
  exact fun _ hy => (h _ hy).trans (le_antisymm he.1 he.2)

theorem uniform_press (hn : Near d) (ho : Occurs d G) (hw : Speed w) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t, ∀ y ∈ levels, press (G t) w y ∈ Icc a b := by
  obtain ⟨k,M,h⟩ := Entire.bounds_of_occurs hn.low ho
  refine ⟨_,_,mul_pos width_pos (one_div_pos.mpr h.upper),
    mul_pos width_pos (one_div_pos.mpr h.pos),fun t _ hy =>
      press_bracket (h.valid t) hw (fun s hs x hx => ?_) hy⟩
  have hu := h.slope t s hs x hx
  exact ⟨one_div_le_one_div_of_le (h.pos.trans_le hu.1) hu.2,one_div_le_one_div_of_le h.pos hu.1⟩

def rescaled (t : ℝ) := t * width^2 / 2
def along (d : ℝ) (G : ℝ → Shape) (w : ℝ → ℝ) (t : ℝ) := trial d (G (rescaled t)) w

theorem H_uniform (hn : Near d) (ho : Occurs d G) (hw : Speed w) :
    ∃ L : ℝ, ∀ t, (along d G w t).H ≤ L := by
  obtain ⟨a,b,ha,hb,h⟩ := uniform_press hn ho hw
  exact ⟨_,fun t => H_upper hn (ho.1 (rescaled t)) hw ha hb (h _)⟩

end TrialFlow

end PeriodicFronts
