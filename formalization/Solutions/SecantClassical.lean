module
public import Solutions.SecantSlope
public import Solutions.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Representatives on the positive strip for physical classical trajectories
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

variable {n m₀ : ST} {Z : ℝ → X d}

structure Positive (ε : ℝ) (Y : ℝ → X d) (n : ST) : Prop where
  field : ContinuousOn (electric Y) (Ioi 0)
  reg : SpatialRegular n
  ae : ∀ t, 0 < t → n t =ᵐ[volume] density (base (Y t))
  range : ∀ t, 0 < t → ∀ x, n t x ∈ Icc (0:ℝ) 1
  ends : ∀ t, 0 < t → Tendsto (n t) atBot (𝓝 0) ∧ Tendsto (n t) atTop (𝓝 1)
  slope : ∀ t, 0 < t →
    Tendsto (spatialD n t) atBot (𝓝 0) ∧ Tendsto (spatialD n t) atTop (𝓝 0)
  time : ∀ t, 0 < t → ∀ x, HasDerivAt (fun u => n u x)
    (pdeRate ε (F ∘ electric Y) n t x) t

theorem positive_of_eq (hε : 0 < ε) (hη : 0 < η) (p : X d)
    (he : ∀ t, 0 < t → evolveX hε hη (base p) t = Y t) :
    Positive ε Y (evolveN hε hη (base p)) := by
  have hy : ∀ t, 0 < t → base (Y t) = evolveD hε hη (base p) t :=
    fun t ht => by rw [← he t ht,evolveX_base hε hη _ ht]
  refine ⟨?_,evolveN_regular hε hη _,?_,fun _ => evolveN_range hε hη _,
    fun _ => evolveN_ends hε hη _,fun _ => evolveN_slope_ends hε hη _,?_⟩
  · apply ((continuous_field d).comp_continuousOn
      ((evolveD_mild hε hη (base p)).2.1.mono Ioi_subset_Ici_self)).congr
    intro t ht
    exact congrArg PeriodicFronts.field (hy _ ht)
  · intro t ht
    rw [hy _ ht]
    exact evolveN_ae hε hη _ ht
  · intro t ht x
    rw [pdeRate,Function.comp_apply,electric,hy _ ht]
    exact evolveN_time hε hη _ ht x

theorem positive_evolve (hε : 0 < ε) (hη : 0 < η) (p : X d) :
    Positive ε (evolveX hε hη (base p)) (evolveN hε hη (base p)) :=
  positive_of_eq hε hη p fun _ _ => rfl

theorem positive_translate (hε : 0 < ε) (hη : 0 < η) (hc : ClassicalOn ε η univ Φ) (s : ℝ) :
    Positive ε (translates Φ s) (evolveN hε hη (base (Φ s))) :=
  positive_of_eq hε hη (Φ s) fun _ ht => evolveX_complete hε hη hc s ht.le

theorem Positive.delta (hn : Positive ε Y n) (hm : Positive ε Z m₀) (ht : 0 < t) :
    diff n m₀ t =ᵐ[volume] deltaN (Y t) (Z t) :=
  (hn.ae _ ht).sub (hm.ae _ ht)

theorem Positive.unique_shift (hm : Positive ε (translates Φ s) m₀)
    (hn : ClassicalDensity ε univ Φ n) (ht : 0 < t) :
    m₀ t = n (s+t) := by
  have hu := hn.2.2.2.2 (s+t) (mem_univ _)
  exact Measure.eq_of_ae_eq ((hm.ae _ ht).trans hu.1.symm) (hm.reg.zero.space ht)
    hu.2.1.continuous

end Attract

end PeriodicFronts
