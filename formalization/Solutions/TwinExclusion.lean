module
public import Solutions.TwinWeak
public import Solutions.PastComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exclusion of matched counterexample families from the weak turn identity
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

theorem Family.Valid.exclude_peak (h₀ : A.Valid W V k K)
    (hr : Law d F w v) (hp : Peak A (Reset.ρ F w v) N f)
    (hw : A.Weak F w N (probe (Reset.ρ F w v) f)) : False := by
  obtain ⟨M,hM,hm⟩ := hr.rho_bound
  have h₁ := (h₀.spread_limit hr hp.trace (Offset.self _)).const_mul (F.travel w * (3/1000))
  have h₂ := ((h₀.discrepancy_zero hr hp.trace hw).add h₀.approach.2.1).const_mul M
  rw [zero_add,mul_zero] at h₂
  have hu : 0 < F.travel w * (3/1000) * variance (Reset.ρ F w v) (profile f) :=
    mul_pos (mul_pos (hr.valid.travel_pos hr.speed) (by norm_num)) hp.pos
  apply hu.not_ge
  apply le_of_tendsto_of_tendsto h₁ h₂
  refine Eventually.of_forall fun i => (h₀.approximation_bound hr hm hM N i).trans ?_
  unfold Family.discrepancy
  linarith only [mul_le_mul_of_nonneg_left (hp.bound i) hM.le]

def WeakTurns (d : ℝ) (F : Shape) (w : ℝ → ℝ) : Prop :=
  ∀ (W V : Window) (k K : ℝ) (A : Family d), A.Valid W V k K →
    ∀ (N : ℕ → ℤ) (f : ℝ → ℝ), Trace A (A.start N) f →
      ∀ (p : ℝ → ℝ) (C : ℝ), Growth p C → (∫ x in levels, p x) = 0 → A.Weak F w N p

theorem law (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F) :
    ∃ v, Law d F w v := by
  apply Reset.law_of_region hf.valid hw
  rcases le_total (gap d) (5/3) with hn|hg
  · exact Or.inl ⟨div_pos (sub_pos.mpr hs) width_pos,hn⟩
  exact Or.inr (Reset.far_span hf hs hw hg)

theorem no_family_of_tests (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F)
    (ht : WeakTurns d F w) : NoFamily d := by
  intro W V k K A h₀
  obtain ⟨v,hr⟩ := law hs hw hf
  obtain ⟨σ,hσ,N,f,hp⟩ := h₀.peak hs hr
  have ha := h₀.along hσ
  obtain ⟨⟨C,hc⟩,hz⟩ := ha.probe_test hr hp.trace
  exact ha.exclude_peak hr hp (ht W V k K _ ha N f hp.trace _ C hc hz)

end Twin

end PeriodicFronts
