module
public import Solutions.TransportRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removal of the smoothing parameter at fixed spatial endpoints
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

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

theorem Drift.load_cont (d : Drift ε h β j) (w : Test W P) (ht : 0 < t) (l r : ℝ) :
    Continuous (fun e => load e l r W h t) := by
  refine continuousOn_univ.mp (Radial.average_cont
    (F := fun e x => W t x * soft e (h t x)) isOpen_univ isCompact_Icc ?_)
  have hw := w.smooth.zero.space ht
  have hh := d.smooth.zero.space ht
  exact ((hw.comp continuous_snd).mul
    ((((hh.comp continuous_snd).pow 2).add (continuous_fst.pow 2)).sqrt)).continuousOn

theorem load_zero (l r t : ℝ) (W h : ST) :
    load 0 l r W h t = ∫ x in Icc l r, W t x * |h t x| := by
  simp only [load,soft,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]

theorem Drift.absolute (d : Drift ε h β j) (w : Test W P)
    (hb : Budget ε T D h β j W P) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T)
    (hc : Limits ε s t C β W P) (hr : l ≤ r) :
    (∫ x in Icc l r, W t x * |h t x|) - (∫ x in Icc l r, W s x * |h s x|) ≤
      C*(endIntegral s t h r + endIntegral s t h l) + (t-s)*D := by
  have hh := (d.load_cont w (hs.trans_le hst) l r).sub (d.load_cont w hs l r)
  have hg : Continuous (fun e => C*(endIntegral s t h r + endIntegral s t h l) +
      (t-s)*allowance D C e l r) := by unfold allowance; fun_prop
  have he := le_of_tendsto_of_tendsto
    (hh.continuousWithinAt (s := Ioi 0) (x := 0))
    (hg.continuousWithinAt (s := Ioi 0) (x := 0))
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono fun _ he => d.rectangle w hb hs hst ht he hc hr)
  simpa only [Pi.sub_apply,load_zero,allowance,mul_zero,zero_mul,add_zero] using he

end Transport

end Attract

end PeriodicFronts
