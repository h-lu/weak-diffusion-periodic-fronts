module
public import Solutions.TwinDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The remaining test reduces to a spatially constant pointwise residual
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

theorem Growth.mul_const (hf : Growth f C) (a : ℝ) : Growth (fun x => a*f x) (|a| * C) :=
  hf.scale continuousOn_const fun _ _ => le_rfl

namespace Family

def residual (A : Family d) (F : Shape) (w : ℝ → ℝ) (N : ℕ → ℤ) (i : ℕ) (x : ℝ) :=
  A.drive N i x + 2*A.correction N i x - F.travel w*A.linearized F w N i x

namespace Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem correction_growth (N : ℕ → ℤ) (i : ℕ) :
    Growth (A.correction N i) (elliptic k*(1+1)*(2*W.long)) :=
  (h₀.good i).correction_growth (h₀.pos i) ((h₀.good i).start_lt (N i)).le
    ((h₀.good i).span (N i))

theorem residual_growth (hr : Law d F w v) (N : ℕ → ℤ) :
    ∃ D, ∀ i, Growth (A.residual F w N i) D := by
  obtain ⟨D,hd⟩ := h₀.linear_growth hr N
  exact ⟨_,fun i => ((h₀.drive_growth N i).add
    ((h₀.correction_growth N i).mul_const 2)).sub ((hd i).mul_const _)⟩

theorem weak_of_residual (hr : Law d F w v) (hs : Station d F) (hh : Trace A (A.start N) f)
    (ht : ∀ x ∈ levels, Tendsto (fun i => A.residual F w N i x) atTop (𝓝 a))
    (hg : Growth g D) (hz : (∫ x in levels, g x) = 0) : A.Weak F w N g := by
  obtain ⟨L,hl⟩ := h₀.residual_growth hr N
  obtain ⟨M,hm⟩ := h₀.linear_growth hr N
  have hu := bracket_small (G := fun i x => A.residual F w N i x-a)
    (J := fun _ => g) (fun i => (hl i).sub (Growth.const a)) (fun _ => hg)
    (fun x hx => by simpa only [sub_self] using (ht x hx).sub_const a)
  have hv := hu.sub ((h₀.correction_test hs hh hg).const_mul 2)
  rw [mul_zero,sub_zero] at hv
  refine hv.congr fun i => ?_
  rw [bracket_comm,bracket_shift hg (hl i) hz]
  unfold residual
  have h₁ := h₀.drive_growth N i
  have h₂ := (h₀.correction_growth N i).mul_const 2
  rw [bracket_sub hg (h₁.add h₂) ((hm i).mul_const (F.travel w)),bracket_add hg h₁ h₂,
    bracket_scale,bracket_scale]
  ring

end Valid
end Family

end Twin

end PeriodicFronts
