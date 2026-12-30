module
public import Solutions.TwinDetect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Choosing turns whose terminal variance approaches the section supremum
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

namespace Coupling.Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem spread_nonneg (hr : Law d F w v) (ha : 0 < H.amp) (t : ℝ) :
    0 ≤ H.spread (Reset.ρ F w v) t :=
  hr.variance_nonneg (h₀.green ha t)

theorem spread_bounded (hr : Law d F w v) (ha : 0 < H.amp) :
    BddAbove (range fun n => H.spread (Reset.ρ F w v) (H.start n)) := by
  obtain ⟨M,hM,hm⟩ := hr.rho_bound
  refine ⟨M*(∫ x in levels, 22*22*Green.size x^2),?_⟩
  rintro _ ⟨n,rfl⟩
  have hh := h₀.growth ha (H.start n)
  have hg := h₀.green ha (H.start n)
  refine (hr.variance_bound hg hm).trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hg.square_integrable (Green.size_sq_integrable.const_mul _)
      measurableSet_Ico ?_) hM.le)
  intro x hx
  rw [Green.square,sq]
  exact (le_abs_self _).trans (hh.product hh hx)

theorem select (hr : Law d F w v) (ha : 0 < H.amp) :
    ∃ n, ∀ j, H.spread (Reset.ρ F w v) (H.start j) ≤
      H.spread (Reset.ρ F w v) (H.finish n) + ε^2 := by
  let u (n : ℤ) := H.spread (Reset.ρ F w v) (H.start n)
  have hp := sub_lt_self (sSup (range u)) (sq_pos_of_pos h₀.visc)
  obtain ⟨_,⟨n,rfl⟩,he⟩ := exists_lt_of_lt_csSup (range_nonempty u) hp
  refine ⟨n-1,fun j => ?_⟩
  have hl : u j ≤ sSup (range u) := le_csSup (h₀.spread_bounded hr ha) (mem_range_self _)
  rw [show H.finish (n-1) = H.start n by simp [finish,start]]
  exact hl.trans (sub_lt_iff_lt_add.mp he).le

end Coupling.Good

def Family.NearMax (A : Family d) (R : ℝ → ℝ) (N : ℕ → ℤ) : Prop :=
  ∀ i j, (A.H i).spread R ((A.H i).start j) ≤
    (A.H i).spread R (A.finish N i) + (A.ε i)^2

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem select (hr : Law d F w v) : ∃ N, A.NearMax (Reset.ρ F w v) N := by
  choose N hn using fun i => (h₀.good i).select hr (h₀.pos i)
  exact ⟨N,hn⟩

theorem not_small (hs : floorS d < sLow) (hr : Law d F w v)
    (hm : A.NearMax (Reset.ρ F w v) N) :
    ¬Tendsto (fun i => (A.H i).spread (Reset.ρ F w v) (A.finish N i)) atTop (𝓝 0) := by
  intro hh
  apply h₀.detect hs hr
  intro J
  have hu := hh.add (h₀.approach.2.1.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at hu
  exact squeeze_zero (fun i => (h₀.good i).spread_nonneg hr (h₀.pos i) _)
    (fun i => hm i (J i)) hu

end Family.Valid

end Twin

end PeriodicFronts
