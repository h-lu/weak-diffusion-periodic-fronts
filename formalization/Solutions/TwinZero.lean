module
public import Solutions.TwinBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Zero amplitude recovers the entire physical state up to one translation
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

namespace Coupling
variable {H : Coupling d}

theorem recover {N R : ST} (hn : FullProfile ε Y N) (hr : FullProfile ε Z R)
    (he : EqOn (quantile d N t) (quantile d R s) openLevels)
    (hx : electric Y t = electric Z s) : Y t = Z s := by
  have hu : N t = R s := by
    ext x
    have hz := hn.level_mem t (x-d)
    have hh := hr.level_quantile s hz
    rw [← he hz,hn.quantile_level] at hh
    simp only [levelFn,add_sub_cancel] at hh
    linarith only [hh]
  apply base_injective
  refine data_ext ?_ hx
  have ha := hn.version t
  rw [hu] at ha
  exact ha.symm.trans (hr.version s)

theorem same_position (he : EqOn f g openLevels) (hr : r = s) :
    EqOn (shapePosition f r) (shapePosition g s) openLevels := by
  intro y hy
  rw [shapePosition,shapePosition,hr,anchored_scaled,anchored_scaled g]
  refine congrArg (· + s*y) (congrArg (y * ·) (intervalIntegral.integral_congr ?_))
  intro a ha
  exact he (level_scale hy ha)

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem zero_shape (ha : H.amp = 0) (t : ℝ) :
    EqOn (centered H.Q.Q (H.f t)) (centered H.P.Q t) openLevels := by
  intro y hy
  have hh := h₀.density t hy
  rw [ha,mul_zero,zero_mul] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp hh)).resolve_left (B_pos hy).ne')

theorem zero_state (ha : H.amp = 0) (t : ℝ) : H.Q.Y (H.f t) = H.P.Y t := by
  obtain ⟨N,hn⟩ := h₀.snd.alt.2.1.fullProfile h₀.visc h₀.relax
  obtain ⟨R,hr⟩ := h₀.fst.alt.2.1.fullProfile h₀.visc h₀.relax
  have hx := h₀.elec h₀.control t
  have hu := h₀.radius t
  rw [ha,mul_zero] at hx hu
  refine recover hn hr ?_ (sub_eq_zero.mp (abs_nonpos_iff.mp hx))
  intro y hy
  rw [← h₀.snd.inv.position hn _ hy,← h₀.fst.inv.position hr _ hy,
    h₀.snd.inv.position_formula hn _ hy,h₀.fst.inv.position_formula hr _ hy]
  exact same_position (h₀.zero_shape ha t) (sub_eq_zero.mp (abs_nonpos_iff.mp hu)) hy

theorem same_orbit (ha : H.amp = 0) : SameOrbit H.P.Y H.Q.Y := by
  have hd (t : ℝ) (ht : H.regular t) : deriv H.f t = 1 := by
    have hu := h₀.speed h₀.control ht
    rw [ha,mul_zero] at hu
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)
  refine ⟨-H.f 0,fun t => ?_⟩
  have hh := h₀.zero_state ha (t + -H.f 0)
  rw [h₀.translation hd,neg_add_cancel_right] at hh
  exact hh

theorem positive (hu : ¬SameOrbit H.P.Y H.Q.Y) : 0 < H.amp :=
  h₀.nonneg.lt_of_ne fun h => hu (h₀.same_orbit h.symm)

end Good

end Coupling

end Twin

end PeriodicFronts
