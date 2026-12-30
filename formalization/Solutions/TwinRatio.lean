module
public import Solutions.TwinSensing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Readout convergence and continuity of both reciprocal slope factors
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

theorem press_cont (t : ℝ) (hx : x ∈ openLevels) :
    ContinuousAt (Function.uncurry H.press) (t,x) := by
  have hv := h₀.snd.rec_joint h₀.read₂ (H.f t) (mem_univ _) x hx
  exact hv.continuousAt.comp (x := (t,x)) (f := fun p : ℝ × ℝ => (H.f p.1,p.2))
    ((h₀.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt

theorem coef_cont (t : ℝ) (hx : x ∈ openLevels) :
    ContinuousAt (Function.uncurry H.coef) (t,x) :=
  (h₀.fst.rec_joint h₀.read₁ t (mem_univ _) x hx).continuousAt.mul (h₀.press_cont t hx)

theorem coef_space (t : ℝ) : ContinuousOn (H.coef t) levels :=
  fun x hx => ((h₀.coef_cont t (levels_open hx)).comp (f := fun y => (t,y)) (x := x)
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end Coupling.Good

namespace Family.Valid
variable (h₀ : A.Valid W V k K) (hs : Station d F) (hv : s ∈ band)
  (ht : Tendsto (A.sensed T) atTop (𝓝 s))
include h₀ hs hv ht

theorem z₁_limit : Tendsto (fun i => (A.H i).P.z (T i)) atTop (𝓝 (F.z s)) :=
  (continuous_snd.tendsto _).comp (hs.read (h₀.primary_legal T) hv ht)

theorem z₂_limit : Tendsto (fun i => (A.H i).Q.z ((A.H i).f (T i))) atTop (𝓝 (F.z s)) :=
  (continuous_snd.tendsto _).comp (hs.read (h₀.secondary_legal T) hv (h₀.other_limit ht))

theorem press_limit (hx : x ∈ levels) :
    Tendsto (fun i => (A.H i).press (T i) x) atTop (𝓝 (F.P s x)) := by
  have hu := hs.slope_limit (h₀.secondary_legal T) hv (h₀.other_limit ht) hx
    (tendsto_const_nhds (x := x))
  rw [Shape.P,one_div]
  exact (hu.const_mul (B x)).inv₀ ((hs.valid.frozen_at hv).1 _ hx).ne'

theorem coef_limit (hx : x ∈ levels) :
    Tendsto (fun i => (A.H i).coef (T i) x) atTop (𝓝 (F.P s x ^ 2)) := by
  have hu := hs.slope_limit (h₀.primary_legal T) hv ht hx (tendsto_const_nhds (x := x))
  have hp : Tendsto (fun i => recSlope (Plan.slope (A.H i).P.Q (T i)) x)
      atTop (𝓝 (F.P s x)) := by
    rw [Shape.P,one_div]
    exact (hu.const_mul (B x)).inv₀ ((hs.valid.frozen_at hv).1 _ hx).ne'
  rw [sq]
  exact hp.mul (h₀.press_limit hs hv ht hx)

end Family.Valid

end Twin

end PeriodicFronts
