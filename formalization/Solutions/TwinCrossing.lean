module
public import Solutions.TwinRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Limit of the normalized crossing and its contribution to the geometric factor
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

def traceValue (F : Shape) (f : ℝ → ℝ) (s : ℝ) := profile f (F.z s)

def crossDiff (F : Shape) (f : ℝ → ℝ) (s : ℝ) :=
  -(-traceValue F f s * F.z s + f (F.z s))/F.vel s (F.z s)

def geomDiff (F : Shape) (f : ℝ → ℝ) (s : ℝ) :=
  -(F.z s + F.z s)*crossDiff F f s

theorem between_limit (ht : Tendsto T atTop (𝓝 x)) (hu : Tendsto U atTop (𝓝 x))
    (hh : ∀ i, S i ∈ uIcc (T i) (U i)) : Tendsto S atTop (𝓝 x) := by
  have hl := ht.min hu
  have hr := ht.max hu
  rw [min_self] at hl
  rw [max_self] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun i => (hh i).1) (fun i => (hh i).2)

theorem Coupling.nB_eq (H : Coupling d) (t : ℝ) :
    H.nB t = -(H.Q.z (H.f t)+H.P.z t)*H.nz t := by
  unfold nB B nz
  ring

namespace Family.Valid
variable (h₀ : A.Valid W V k K) (hs : Station d F)
    (hh : Trace A T f) (hu : Offset T U C) (hv : s ∈ band)
    (ht : Tendsto (A.sensed U) atTop (𝓝 s))
include h₀ hs hh hu hv ht

theorem crossing_limit :
    Tendsto (fun i => (A.H i).nz (U i)) atTop (𝓝 (crossDiff F f s)) := by
  choose Y hy he using fun i => (h₀.good i).cross_secant (h₀.pos i) (U i)
  have hz := hs.valid.level hv
  have h₁ := h₀.z₁_limit hs hv ht
  have h₂ := h₀.z₂_limit hs hv ht
  have hd := hs.slope_limit (h₀.secondary_legal U) hv (h₀.other_limit ht) hz
    (between_limit h₂ h₁ hy)
  have ha := (h₀.freeze_first hh hu).along hz tendsto_id h₁
  have hb := (h₀.radius_limit hs hh hu hv ht).mul h₁
  exact (((hb.add ha).neg).div hd (hs.valid.vel_pos hv hz).ne').congr fun i => (he i).symm

theorem geometry_limit :
    Tendsto (fun i => (A.H i).nB (U i)) atTop (𝓝 (geomDiff F f s)) := by
  have hz := ((h₀.z₂_limit hs hv ht).add (h₀.z₁_limit hs hv ht)).neg
  exact (hz.mul (h₀.crossing_limit hs hh hu hv ht)).congr fun i => (nB_eq _ _).symm

end Family.Valid

end Twin

end PeriodicFronts
