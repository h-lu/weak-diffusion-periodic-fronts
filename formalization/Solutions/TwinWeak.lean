module
public import Solutions.TwinFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction of the variance discrepancy to a single fixed zero-mean test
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

def Family.Weak (A : Family d) (F : Shape) (w : ℝ → ℝ) (N : ℕ → ℤ) (p : ℝ → ℝ) : Prop :=
  Tendsto (fun i => bracket p (A.drive N i) - F.travel w * bracket p (A.linearized F w N i))
    atTop (𝓝 0)

def Family.approximation (A : Family d) (R : ℝ → ℝ) (F : Shape) (w : ℝ → ℝ)
    (N : ℕ → ℤ) (i : ℕ) :=
  F.travel w * bracket (A.compare R (A.start N) (A.start N) i) (A.linearized F w N i)

def Family.discrepancy (A : Family d) (R : ℝ → ℝ) (F : Shape) (w : ℝ → ℝ)
    (N : ℕ → ℤ) (i : ℕ) :=
  (A.H i).balance R (A.ε i) (A.start N i) (A.finish N i) - A.approximation R F w N i

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem discrepancy_zero (hr : Law d F w v) (hh : Trace A (A.start N) f)
    (hw : A.Weak F w N (probe (Reset.ρ F w v) f)) :
    Tendsto (A.discrepancy (Reset.ρ F w v) F w N) atTop (𝓝 0) := by
  obtain ⟨D,hd⟩ := h₀.linear_growth hr N
  have ht := h₀.centered_replace hr hh (h₀.complete N) (h₀.drive_growth N)
  have hu := h₀.centered_replace hr hh (Offset.self _) hd
  have hv := (ht.add hw).sub (hu.const_mul (F.travel w))
  rw [zero_add,mul_zero,sub_zero] at hv
  refine hv.congr (fun i => ?_)
  dsimp only [Family.discrepancy,Family.approximation,Family.compare,Family.start,Family.finish,
    Family.drive]
  rw [(h₀.good i).balance_exact hr (h₀.pos i) ((h₀.good i).start_lt (N i)).le]
  ring

theorem approximation_bound (hr : Law d F w v)
    (hm : ∀ x ∈ levels, Reset.ρ F w v x ≤ M) (hM : 0 < M) (N : ℕ → ℤ) (i : ℕ) :
    F.travel w * (3/1000) * (A.H i).spread (Reset.ρ F w v) (A.start N i) ≤
      -M * A.approximation (Reset.ρ F w v) F w N i := by
  have ht := hr.valid.travel_pos hr.speed
  have ha := (h₀.good i).balance_linear hr (h₀.pos i) (A.start N i)
  have hb := hr.variance_bound ((h₀.good i).green (h₀.pos i) (A.start N i)) hm
  unfold Green.square at hb
  unfold Family.approximation Family.compare Family.linearized spread
  linarith only [mul_le_mul_of_nonneg_left ha (mul_pos hM ht).le,
    mul_le_mul_of_nonneg_left hb ht.le]

end Family.Valid

end Twin

end PeriodicFronts
