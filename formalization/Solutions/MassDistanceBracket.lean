module
public import Solutions.MassDistanceCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure bracketing by elementary scalar inequalities at chosen radii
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

def outerLo (s r : ℝ) := max (tailBelow s r) (base r-52191/100000*s*r^2)

def outerHi (s r : ℝ) := min (tailAbove s r) (base r)

def innerHi (s x z : ℝ) :=
  min (above s z) (distance x + (z-x)*(52191/100000*s))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem outer_floor (hp : 0 < p) (hs : p*Sweep.reach f ≤ s)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    outerLo s x ≤ p*mass f w p y := by
  have hd := Sweep.reach_pos hf
  have ht := div_pos ((mul_pos hp hd).trans_le hs) hd
  refine le_trans ?_ (mass_order hf hw hp ((le_div_iff₀ hd).mpr hs) hx hy hxy)
  have hl := (mass_range hf hw ht hx).1
  have hu := (mass_simple hf hw ht hx).1
  rw [div_mul_cancel₀ _ hd.ne'] at hl
  have he : s/Sweep.reach f*tariff f = 52191/100000*s := by rw [tariff]; field_simp
  rw [he] at hu
  exact max_le hl hu

theorem outer_ceiling (hs : 0 < s) (hp : s ≤ p*Sweep.reach f)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    p*mass f w p x ≤ outerHi s y := by
  have hd := Sweep.reach_pos hf
  have ht := div_pos hs hd
  refine (mass_order hf hw ht ((div_le_iff₀ hd).mpr hp) hx hy hxy).trans ?_
  have hi := (mass_range hf hw ht hy).2
  rw [div_mul_cancel₀ _ hd.ne'] at hi
  exact le_min hi (mass_simple hf hw ht hy).2

theorem inner_ceiling (hp : 0 < p) (hs : p*Sweep.reach f ≤ s)
    (hx : x ∈ levels) (hz : z ∈ levels) (hxz : x ≤ z) :
    defect f w p z ≤ innerHi s x z := by
  refine le_min (compare_above hf hw hz hz le_rfl hp hs)
    ((remainder hf hw hx hz hxz hp).trans ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxz))
  rw [tariff,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

variable (hn : Near d)
include hn

theorem certify_floor (hp : 0 < p) (hs : p*Sweep.reach f ≤ s)
    (hr : r ∈ Ioc (0:ℝ) 1) (hx : x ∈ levels) (hx' : x ≤ 1-r)
    (he : p*gap d ≤ outerLo s r)
    (hi : p*scaledMass d + innerHi s x (1-r) ≤ distance (1-r)) :
    p ≤ center d f w :=
  center_lower hn hf hw hp hr (he.trans (outer_floor hf hw hp hs
    (Ioc_subset_Icc_self hr) (Ioc_subset_Icc_self hr) le_rfl))
    ((add_le_add le_rfl (inner_ceiling hf hw hp hs hx (short_level hr) hx')).trans hi)

theorem certify_ceiling (hp : 0 < p) (hs : 0 < s) (hs' : s ≤ p*Sweep.reach f)
    (hr : r ∈ Ioc (0:ℝ) 1) (he : outerHi s r ≤ p*gap d)
    (hi : distance (1-r) ≤ p*scaledMass d + below s (1-r)) :
    center d f w ≤ p :=
  center_upper hn hf hw hp hr ((outer_ceiling hf hw hs hs'
    (Ioc_subset_Icc_self hr) (Ioc_subset_Icc_self hr) le_rfl).trans he)
    (hi.trans (add_le_add le_rfl (compare_below hf hw (short_level hr)
      (short_level hr) le_rfl hs hs')))

end MassDistance

end PeriodicFronts
