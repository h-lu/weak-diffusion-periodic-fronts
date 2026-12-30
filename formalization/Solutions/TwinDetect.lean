module
public import Solutions.TwinInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A nonvanishing variance is detected on the incoming section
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

def Family.Dies (A : Family d) (R : ℝ → ℝ) : Prop :=
  ∀ N : ℕ → ℤ, Tendsto (fun i => (A.H i).spread R (A.start N i)) atTop (𝓝 0)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem local_vanish (hr : Law d F w v) (hd : A.Dies (Reset.ρ F w v))
    (T X : ℕ → ℝ) (hx : x ∈ levels) (hl : Tendsto X atTop (𝓝 x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun i => |(A.H (σ i)).height (T (σ i)) (X (σ i))|+
        |(A.H (σ i)).first (T (σ i)) (X (σ i))|) atTop (𝓝 0) := by
  obtain ⟨N,hn⟩ := h₀.preceding T
  obtain ⟨σ,hσ,g,hg⟩ := h₀.extract (A.start N)
  obtain ⟨h₁,h₂⟩ := (h₀.along hσ).vanishing hr hg ((hd N).comp hσ.tendsto_atTop)
  have hy := hl.comp hσ.tendsto_atTop
  have hp := ((h₀.along hσ).freeze_first hg (hn.along hσ)).along hx tendsto_id hy
  have hq := ((h₀.along hσ).freeze_height hg (hn.along hσ)).along hx tendsto_id hy
  have hu := hq.abs.add hp.abs
  rw [h₁ hx,h₂ hx,abs_zero,zero_add] at hu
  exact ⟨σ,hσ,hu⟩

theorem detect (hs : floorS d < sLow) (hr : Law d F w v) :
    ¬A.Dies (Reset.ρ F w v) := by
  intro hd
  obtain ⟨b,hb,δ,hδ,he⟩ := h₀.signal hs
  obtain ⟨j,hj⟩ := eventually_atTop.mp he
  choose! T X hm hx using hj
  obtain ⟨x,ha,σ,hσ,hl⟩ := isCompact_Icc.tendsto_subseq' (x := X)
    (eventually_atTop.mpr ⟨j,hm⟩).frequently
  have hv : (A.along σ).Dies (Reset.ρ F w v) := by
    intro N
    let P := Function.extend σ N (fun _ => 0)
    have hp : P ∘ σ = N := funext (hσ.injective.extend_apply N (fun _ => 0))
    rw [← hp]
    exact (hd P).comp hσ.tendsto_atTop
  obtain ⟨τ,hτ,ht⟩ := (h₀.along hσ).local_vanish hr hv (T ∘ σ) (X ∘ σ)
    (sub_levels hb ha) hl
  obtain ⟨i,hi,hu⟩ := ((ht.eventually_lt_const hδ).and
    ((hσ.comp hτ).tendsto_atTop.eventually (eventually_ge_atTop j))).exists
  exact (hx (σ (τ i)) hu).not_ge hi.le

end Family.Valid

end Twin

end PeriodicFronts
