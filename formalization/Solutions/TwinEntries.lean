module
public import Solutions.TwinAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the entry mismatch on the doubly infinite sequence
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

theorem doubly_infinite {e : ℤ → ℝ} (hb : BddAbove (range e))
    (hn : ∀ n, 0 ≤ e n) (hp : 0 ≤ c) (hc : 2*c ≤ 1) (hm : 0 ≤ M)
    (hs : ∀ n, e (n+1) ≤ c*(e n+M)) (n : ℤ) : e n ≤ 2*c*M ∧ e n ≤ M := by
  let U := sSup (range e)
  have hi (n) : e n ≤ U := le_csSup hb (mem_range_self n)
  have hu : U ≤ c*(U+M) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have hh := hs (j-1)
    rw [sub_add_cancel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (hi _) le_rfl) hp)
  have hh : U ≤ M := by
    have h := mul_le_mul_of_nonneg_right hc (add_nonneg ((hn n).trans (hi n)) hm)
    linarith only [hu,h]
  exact ⟨(hi n).trans (hu.trans (by linarith only [mul_le_mul_of_nonneg_left hh hp])),
    (hi n).trans hh⟩

def error (H : Coupling d) (n : ℤ) := |sensor H.P.Y (H.P.hit n)-sensor H.Q.Y (H.Q.hit n)|

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem small_pos : 0 < smallC k K :=
  nextC_pos (half_pos h₀.pos) (levelC_pos h₀.pos h₀.big)

theorem entries_bdd : BddAbove (range H.error) := by
  refine ⟨28,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (abs_sub _ _).trans ((add_le_add ((h₀.frame₁ n).sensor_bound _)
    ((h₀.frame₂ n).sensor_bound _)).trans (by norm_num))

theorem entries (hc : H.Control k K η M) (n : ℤ) :
    H.error n ≤ 2*smallC k K*(root η)^2*M ∧ H.error n ≤ M := by
  rw [mul_assoc 2 (smallC k K)]
  exact doubly_infinite h₀.entries_bdd (fun _ => abs_nonneg _)
    (mul_nonneg h₀.small_pos.le (sq_nonneg _)) (by rw [← mul_assoc]; exact h₀.shrink)
    (hc 0).error_nn (fun i => Estimate.physical_next (P := H.P.leg i) (Q := H.Q.leg i) (h₀.orient i) (hc i)) n

theorem entry_eq (n : ℤ) : entry (H.left n) (H.right n) = H.error n := by
  rw [entry,left,right,z_gap (h₀.orient n),abs_sub_comm]
  rfl

theorem cost (hc : H.Control k K η M) (n : ℤ) : budget (H.left n) (H.right n) M ≤ 2*M := by
  rw [budget,h₀.entry_eq,two_mul]
  exact add_le_add (h₀.entries hc n).2 le_rfl

theorem sensor_gap (n : ℤ) (t : ℝ) : |gapZ (H.left n) (H.right n) H.f t| = |H.ds t| := by
  rw [gapZ,left,right,z_gap (h₀.orient n)]
  rfl

theorem field_gap (n : ℤ) (t : ℝ) : |gapX (H.left n) (H.right n) H.f t| = |H.dE t| := by
  change |-side n*(electric H.Q.Y (H.f t)+3/50)- -side n*(electric H.P.Y t+3/50)| = _
  rw [← mul_sub,abs_mul,(h₀.orient n).neg_abs,one_mul,add_sub_add_right_eq_sub]
  rfl

end Good

end Coupling

end Twin

end PeriodicFronts
