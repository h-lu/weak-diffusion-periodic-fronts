module
public import Solutions.TwinWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing variance forces both primitives to vanish along a bounded turn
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

theorem Weighted.flat (hr : Law d F w v) (hf : Growth f C)
    (hz : f 0 = 0) (he : variance (Reset.ρ F w v) f = 0) : EqOn f (fun _ => 0) levels := by
  let m := Reset.average (Reset.ρ F w v) f / Reset.mass (Reset.ρ F w v)
  obtain ⟨hi,hm⟩ := square_average hr.rho_int (first_int hr hf) (second_int hr hf) m
  have hu : (∫ x in levels, Reset.ρ F w v x*(f x-m)^2) = 0 := by
    refine hm.trans (Eq.trans ?_ he)
    have hp := hr.mass_pos
    unfold variance m
    field_simp
    <;> ring
  have hn : 0 ≤ᵐ[volume.restrict levels] fun x => Reset.ρ F w v x*(f x-m)^2 :=
    LevelTransition.ae_level.mono (fun _ hx => mul_nonneg (hr.positive hx).le (sq_nonneg _))
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hu
  have hc : ContinuousOn (fun x => Reset.ρ F w v x*(f x-m)^2) levels :=
    hr.rho_cont.mul ((hf.cont.sub continuousOn_const).pow _)
  have ht := Measure.eqOn_Ico_of_ae_eq volume ha hc continuousOn_const
  have hh (x : ℝ) (hx : x ∈ levels) : f x = m := by
    have hq : Reset.ρ F w v x * (f x-m)^2 = 0 := ht hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (hr.positive hx).ne'))
  exact fun y hy => (hh y hy).trans ((hh 0 zero_level).symm.trans hz)

def Coupling.spread (H : Coupling d) (R : ℝ → ℝ) (t : ℝ) := variance R (H.height t)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem height_growth (T : ℕ → ℝ) (i : ℕ) : Growth ((A.H i).height (T i)) 22 :=
  (h₀.good i).growth (h₀.pos i) _

theorem profile_growth (hh : Trace A T f) : Growth (profile f) 22 :=
  Growth.limit (h₀.height_growth T) (hh.height.mono (fun _ hx => levels_open hx))

theorem spread_limit (hr : Law d F w v) (hh : Trace A T f) (hu : Offset T U C) :
    Tendsto (fun i => (A.H i).spread (Reset.ρ F w v) (U i)) atTop
      (𝓝 (variance (Reset.ρ F w v) (profile f))) :=
  Weighted.variance_limit hr (h₀.height_growth U) (h₀.freeze_height hh hu)

theorem vanishing (hr : Law d F w v) (hh : Trace A T f)
    (hv : Tendsto (fun i => (A.H i).spread (Reset.ρ F w v) (T i)) atTop (𝓝 0)) :
    EqOn f (fun _ => 0) levels ∧ EqOn (profile f) (fun _ => 0) levels := by
  have he := tendsto_nhds_unique (h₀.spread_limit hr hh (Offset.self T)) hv
  have ht := Weighted.flat hr (h₀.profile_growth hh) (profile_zero f) he
  refine ⟨profile_inj hh.cont continuousOn_const hh.zero (fun y hy => ?_),ht⟩
  simpa [profile,anchored] using ht hy

end Family.Valid

end Twin

end PeriodicFronts
