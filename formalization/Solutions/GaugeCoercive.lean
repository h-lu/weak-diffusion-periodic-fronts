module
public import Solutions.GaugePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The selected turn contradicts strict variance dissipation if the averaged limit holds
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


theorem Slice.coercive (hf : Slice f C) (hr : Law d F w v) :
    bracket (centeredTest (Reset.ρ F w v) (potential f) (potential f))
      (linear F w (potential f)) ≤ -(3/1000)*(∫ x in levels, (potential f x)^2) := by
  have hs := hf.green
  let c := center (Reset.ρ F w v) (potential f) (potential f)
  have ht := hr.stationary hs.domain
  apply le_trans _ (hr.coercive hs hf.zero_at_origin)
  apply le_of_eq
  have he : (fun x => centeredTest (Reset.ρ F w v) (potential f) (potential f) x *
      linear F w (potential f) x) =
      fun x => Reset.form F w v (potential f) x -
        c*(Reset.ρ F w v x * linear F w (potential f) x) := by
    ext x
    unfold Reset.form centeredTest c
    ring
  rw [bracket,he,integral_sub (hr.form_int hs) (ht.1.const_mul c),integral_const_mul,
    ht.2,mul_zero,sub_zero]
  rfl

theorem Slice.strict (hf : Slice f C) (hr : Law d F w v)
    (hp : 0 < spread (Reset.ρ F w v) f) :
    bracket (centeredTest (Reset.ρ F w v) (potential f) (potential f))
      (linear F w (potential f)) < 0 := by
  obtain ⟨M,hM,hm⟩ := hr.rho_bound
  have hi := pos_of_mul_pos_right (hp.trans_le (hr.variance_bound hf.green hm)) hM.le
  exact (hf.coercive hr).trans_lt (mul_neg_of_neg_of_pos (by norm_num) hi)

theorem UniformBatch.exclude_peak (h : UniformBatch A W k K L C) (hr : Law d F w v)
    (hp : PeakTurn A (Reset.ρ F w v) N f) (ha : Averaged A N F w f) : False := by
  have ht := h.approach.2.1.neg
  rw [neg_zero] at ht
  have hu := le_of_tendsto_of_tendsto ht (h.balance_limit hr hp.earlier hp.trace ha)
    (Eventually.of_forall hp.bound)
  exact (mul_neg_of_pos_of_neg (hr.valid.travel_pos hr.speed)
    ((hp.trace.slice h).strict hr hp.pos)).not_ge hu

def TurnLimit (d : ℝ) (F : Shape) (w : ℝ → ℝ) :=
  ∀ (W : Window) (k K L C : ℝ) (A : ℕ → Sample d), UniformBatch A W k K L C →
    ∀ (N : ℕ → ℤ) (f : ℝ → ℝ), Earlier A N →
    Snapshot A ((diagonal A).start N) f → Averaged A N F w f

theorem no_uniform_of_turn_limit (hs : floorS d < sLow)
    (hw : Speed w) (hf : Anchor d w F) (ht : TurnLimit d F w) : NoUniform d := by
  intro W k K L C A h
  obtain ⟨v,hr⟩ := Twin.law hs hw hf
  obtain ⟨σ,hσ,N,f,hp⟩ := h.peak hr
  exact (h.along hσ).exclude_peak hr hp (ht W k K L C _ (h.along hσ) N f hp.earlier hp.trace)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
