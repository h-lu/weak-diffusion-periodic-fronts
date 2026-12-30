module
public import Solutions.ShiftCutDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The partial mass correction for the optimized exterior integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def portion (d : ℝ) (f : Shape) (y l : ℝ) :=
  (gap d - actualMass f (1-y))/(2*l)

def admissible (d y : ℝ) := Ioc 0 (capLength d) ∩ Ici (1-y)

def term (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  lineIntegral f w p ((TrialFlow.trial d f w).W y p) y

def correction (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  portion d f y ((TrialFlow.trial d f w).W y p)

def price (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  term d f w p y + (scaledMass d + correction d f w p y)

theorem balance_eq (d : ℝ) (f : Shape) (hy : y ∈ Icc (0:ℝ) 1) (hl : 0 < l) (he : 1-y ≤ l) :
    balanceCost d f l y = scaledMass d + portion d f y l := by
  have ha : actualMass f (1-y) = 2 * Green.after (low f) y := by
    rcases hy.2.eq_or_lt with he|he
    · subst y
      simp [actualMass,Green.after]
    exact actual_level f ⟨hy.1,he⟩
  rw [balanceCost,actualPart,cut_after hl (sub_le_comm.mp he),portion,ha]
  ring

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf

omit [FirstCountableTopology E] in
theorem portion_cont (hY : ContinuousOn Y S) (hL : ContinuousOn L S)
    (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) (hl : ∀ e ∈ S, 0 < L e) :
    ContinuousOn (fun e => portion d f (Y e) (L e)) S :=
  (continuousOn_const.sub ((end_cont hf).comp hY (fun _ he => hy _ he))).div
    (continuousOn_const.mul hL) (fun _ he => (mul_pos two_pos (hl _ he)).ne')

include hw

theorem cut_price_cont (hy : y ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun z : ℝ × ℝ => cutPrice d f w z.1 y z.2)
      (Ioi 0 ×ˢ admissible d y) := by
  have h₀ := ext_level hf hy
  have hc := line_cont (S := Ioi 0 ×ˢ admissible d y) hf hw continuous_fst.continuousOn
    continuous_snd.continuousOn continuousOn_const (fun _ he => he.1) (fun _ he => he.2.1.1)
      (fun _ _ => h₀)
  have hb := portion_cont (S := Ioi (0:ℝ) ×ˢ admissible d y) hf continuousOn_const
    continuous_snd.continuousOn (fun _ _ => h₀) (fun _ he => he.2.1.1)
  refine (hc.add ((continuousOn_const (c := scaledMass d)).add hb)).congr (fun u hu => ?_)
  rw [cutPrice,balance_eq d f h₀ hu.2.1.1 hu.2.2]
  rfl

include hn

theorem width_admissible (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    (TrialFlow.trial d f w).W y p ∈ admissible d y :=
  let h := W_bounds hn hf hw hp hy
  ⟨⟨h.1,h.2.2⟩,h.2.1⟩

theorem price_eq (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    price d f w p y = cutPrice d f w p y ((TrialFlow.trial d f w).W y p) := by
  have h := width_admissible hn hf hw hp hy
  rw [cutPrice,balance_eq d f (ext_level hf hy) h.1.1 h.2]
  rfl

end ShiftMode

end PeriodicFronts
