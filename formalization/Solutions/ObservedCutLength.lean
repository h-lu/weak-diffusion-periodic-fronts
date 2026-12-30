module
public import Solutions.ResponseThird
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds for the end width on a pressure interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedCut
open TrialFlow TraceCost ObservationRate Sweep CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem width_of_mass (hp : 0 < p) (hl : l ∈ Icc 0 (capLength d))
    (hm : mass f w p l ≤ gap d) : l ≤ widthEnd d f w p := by
  by_contra! h
  have ht := (FixedTail.end_free hn hf hw hp (h.trans_le hl.2)).1
  have he := end_mem hn hf hw hp
  have hi : l ∈ Icc (0:ℝ) 1 := ⟨hl.1,hl.2.trans (cap_spec hn).1.2.le⟩
  have hh := (mass_inc hf hw hp) (EndGap.short_strip (Ioc_subset_Icc_self he))
    (EndGap.short_strip hi) h
  exact hh.not_ge (hm.trans ht.ge)

theorem width_test (hp : 0 < p) (hl : l ∈ Icc 0 (capLength d))
    (hs : 0 < s) (hs' : s ≤ p*reach f) (he : MassDistance.outerHi s l ≤ p*gap d) :
    l ≤ widthEnd d f w p := by
  have hi : l ∈ Icc (0:ℝ) 1 := ⟨hl.1,hl.2.trans (cap_spec hn).1.2.le⟩
  exact width_of_mass hn hf hw hp hl (le_of_mul_le_mul_left
    ((MassDistance.outer_ceiling hf hw hs hs' hi hi le_rfl).trans he) hp)

theorem uniform_width (hp : 0 < p) (hl : l ∈ Icc 0 (capLength d))
    (hs : 0 < s) (hs' : s ≤ p*reach f) (he : MassDistance.outerHi s l ≤ p*gap d)
    (hu : p ≤ u) (hv : p ≤ v) : ∀ t ∈ uIcc u v, l ≤ widthEnd d f w t := by
  intro t ht
  have hh := (le_min hu hv).trans ht.1
  exact width_test hn hf hw (hp.trans_le hh) hl hs
    (hs'.trans (mul_le_mul_of_nonneg_right hh (reach_pos hf).le))
    (he.trans (mul_le_mul_of_nonneg_right hh hn.1.le))

end ObservedCut

end PeriodicFronts
