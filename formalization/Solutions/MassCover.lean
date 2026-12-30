module
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import ProofInterfaces.Dissipation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exact overlap of the open endpoint and all eight closed mass bands
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem width_pos : 0 < width := sub_pos.mpr band_order

theorem Plan.Near.low (h : Near d) : floorS d < sLow :=
  sub_pos.mp ((div_pos_iff_of_pos_right width_pos).mp h.1)

theorem open_end_overlap : cut 0 < exp (-32) := by
  have h₁ : exp 1 ≤ (11:ℝ)/4 := exp_one_lt_d9.le.trans (by norm_num)
  have he := pow_le_pow_left₀ (exp_pos _).le h₁ 32
  rw [← exp_nat_mul,show ((32:ℕ):ℝ) * 1 = 32 by norm_num] at he
  change (1 : ℝ) / 2^47 < exp (-32)
  rw [exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (exp_pos _) (he.trans_lt (by norm_num))

/-- Resolve the exact endpoint inequalities before selecting a closed band.
Each equality at a breakpoint belongs to the earlier band. -/
theorem gap_cases (h : Near d) :
    gap d ≤ exp (-32) ∨ ∃ i : Fin 8, gap d ∈ Icc (cut i.castSucc) (cut i.succ) := by
  rcases le_or_gt (gap d) (exp (-32)) with h0 | h0
  · exact Or.inl h0
  right
  have hl := open_end_overlap.trans h0
  rcases le_or_gt (gap d) (cut 1) with h1 | h1
  · exact ⟨0,hl.le,h1⟩
  rcases le_or_gt (gap d) (cut 2) with h2 | h2
  · exact ⟨1,h1.le,h2⟩
  rcases le_or_gt (gap d) (cut 3) with h3 | h3
  · exact ⟨2,h2.le,h3⟩
  rcases le_or_gt (gap d) (cut 4) with h4 | h4
  · exact ⟨3,h3.le,h4⟩
  rcases le_or_gt (gap d) (cut 5) with h5 | h5
  · exact ⟨4,h4.le,h5⟩
  rcases le_or_gt (gap d) (cut 6) with h6 | h6
  · exact ⟨5,h5.le,h6⟩
  rcases le_or_gt (gap d) (cut 7) with h7 | h7
  · exact ⟨6,h6.le,h7⟩
  exact ⟨7,h7.le,h.2⟩

theorem mass_form_of_cover (he : OpenEndGoal) (hb : BoundedCoverGoal) : MassFormGoal := by
  intro d h
  rcases gap_cases h with h₀ | ⟨i,hi⟩
  · exact he d h h₀
  exact hb i d h hi

end PeriodicFronts
