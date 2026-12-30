module
public import Solutions.MassDistanceSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two exterior mass tests for all normalized lengths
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem mass_between (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) :
    let s := p*Sweep.reach f
    p * (mass f w p y - mass f w p x) ∈
      Icc (tailBelow s y - tailBelow s x) (tailAbove s y - tailAbove s x) := by
  let s := p*Sweep.reach f
  have hl := slack_lower hf hw hp (a := 3/5*s) (b := -(137/1000)*s^2)
    (c := 3/250*s^3) (k := 0) (fun t ht => (density_range hf hw ht hp).2.trans_eq
      (above_eq _ _).symm) hx hy hxy
  have hu := slack_upper hf hw hp (a := 19/40*s) (b := -(441/5000)*s^2)
    (c := 67/10000*s^3) (k := -(9/50000)*s^4) (fun t ht => (below_eq _ _).trans_le
      (density_range hf hw ht hp).1) hx hy hxy
  unfold slack at hl hu
  change _ ∈ Icc (tailBelow s y - tailBelow s x) (tailAbove s y - tailAbove s x)
  unfold tailBelow tailAbove
  constructor <;> linarith only [hl,hu]

theorem mass_range (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) :
    p * mass f w p x ∈ Icc (tailBelow (p*Sweep.reach f) x)
      (tailAbove (p*Sweep.reach f) x) := by
  simpa only [tailBelow,tailAbove,mass_zero,tail_zero,sub_zero] using
    mass_between hf hw hp (left_mem_Icc.mpr zero_le_one) hx hx.1

theorem mass_simple (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) :
    p * mass f w p x ∈ Icc (base x-p*tariff f*x^2) (base x) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one' ℝ)
  have hl := slack_lower hf hw hp (a := p*tariff f) (b := 0) (c := 0) (k := 0)
    (fun t ht => by simpa [polynomial] using (density_mem hf hw ht hp).2) h₀ hx hx.1
  have hu := slack_upper hf hw hp (a := 0) (b := 0) (c := 0) (k := 0)
    (fun t ht => by simpa [polynomial] using (density_mem hf hw ht hp).1) h₀ hx hx.1
  rw [slack_zero,slack] at hl hu
  simp only [tail,weighted,zero_mul,zero_div,add_zero,sub_zero,zero_sub,neg_zero] at hl hu
  constructor <;> linarith only [hl,hu]

theorem mass_order (hp : 0 < p) (hpq : p ≤ q)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    q * mass f w q x ≤ p * mass f w p y := by
  have he : q * mass f w q x ≤ p * mass f w p x := by
    rcases hx.1.eq_or_lt with he|hh
    · simp [← he,mass_zero]
    simpa only [sub_sub_cancel] using scaled_mass_anti hf hw (short_level ⟨hh,hx.2⟩) hp hpq
  exact he.trans (mul_le_mul_of_nonneg_left
    ((mass_inc hf hw hp).monotoneOn (short_strip hx) (short_strip hy) hxy) hp.le)

end MassDistance

end PeriodicFronts
