module
public import Solutions.GaugeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pointwise limit suffices for the variance increment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

open Reset


def test (A : ℕ → Sample d) (N : ℕ → ℤ) (R : ℝ → ℝ) (i : ℕ) :=
  centeredTest R (potential ((A i).shape ((diagonal A).start N i)))
    (potential ((A i).shape ((diagonal A).finish N i)))

def Averaged (A : ℕ → Sample d) (N : ℕ → ℤ) (F : Shape) (w f : ℝ → ℝ) :=
  ∀ x ∈ levels, Tendsto (fun i => change A N i x) atTop
    (𝓝 (F.travel w*Reset.rate F w (potential f) x))

namespace UniformBatch
variable (h : UniformBatch A W k K L C)
include h

theorem tests (hr : Law d F w v) (he : Earlier A N)
    (hs : Snapshot A ((diagonal A).start N) f) :
    let R := Reset.ρ F w v
    (∃ D : ℝ, ∀ i, Growth (test A N R i) D) ∧ ∀ x ∈ levels,
      Tendsto (fun i => test A N R i x) atTop (𝓝 (centeredTest R (potential f) (potential f) x)) := by
  have ht := h.freeze hs (h.finish_past he) (h.complete N)
  have hf := fun i => (h.slice (hs.past i)).growth
  have hg := fun i => (h.slice (ht.past i)).growth
  have ha := hs.height.mono (fun _ hx => levels_open hx)
  have hb := ht.height.mono (fun _ hx => levels_open hx)
  have hc := ((Twin.Weighted.first_limit hr hf ha).add
    (Twin.Weighted.first_limit hr hg hb)).div_const (Reset.mass (Reset.ρ F w v))
  obtain ⟨D,hd⟩ := hc.abs.bddAbove_range
  obtain ⟨M,hm⟩ := Twin.Weighted.bound hr
  exact ⟨⟨M*(C+C+D),fun i => centered_growth (hf i) (hg i) hr.rho_cont hm (hd (mem_range_self i))⟩,
    fun x hx => (((ha.point hx).add (hb.point hx)).sub hc).const_mul (Reset.ρ F w v x)⟩

theorem balance_limit (hr : Law d F w v) (he : Earlier A N)
    (hs : Snapshot A ((diagonal A).start N) f) (ha : Averaged A N F w f) :
    let R := Reset.ρ F w v
    Tendsto (fun i => (A i).balance R ((diagonal A).start N i) ((diagonal A).finish N i)) atTop
      (𝓝 (F.travel w * bracket (centeredTest R (potential f) (potential f))
        (linear F w (potential f)))) := by
  obtain ⟨⟨D,hd⟩,ht⟩ := h.tests hr he hs
  have hf := hs.slice h
  obtain ⟨M,_,hm⟩ := hr.linear_bound hf.source.pos
  have hl : Growth (linear F w (potential f)) M :=
    ⟨hr.linear_cont hf.green.domain,hm _ _ hf.green⟩
  obtain ⟨P,hP⟩ := Twin.Weighted.centered_size hr hf.growth hf.growth
  have hz := Twin.Weighted.centered_zero hr hf.growth hf.growth
  have hh := Growth.pair_limit hd (h.change_growth he) ht ha
  let p := centeredTest (Reset.ρ F w v) (potential f) (potential f)
  change Tendsto (fun i => bracket (test A N (Reset.ρ F w v) i) (change A N i)) atTop
    (𝓝 (bracket p (fun x => F.travel w*Reset.rate F w (potential f) x))) at hh
  rw [bracket_scale] at hh
  unfold Reset.rate at hh
  rw [bracket_shift hP hl hz] at hh
  exact hh.congr (fun i => (h.pair_change hr he i).symm)

end UniformBatch


end Gauge

end PastFlow

end Attract

end PeriodicFronts
