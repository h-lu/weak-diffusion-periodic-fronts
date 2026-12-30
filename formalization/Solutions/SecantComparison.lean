module
public import Solutions.SecantProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Applying comparison to the physical flow at an arbitrary phase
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

variable {n m₀ : ST}

theorem ProfileControl.compare (c : ProfileControl ε ν M K Φ n)
    (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ) (hν : 0 < ν) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc (0:ℝ) T, dist (evolveX hε hη (base p) t) (Φ (s+t)) ≤ D)
    (hs : ∀ t ∈ Ioc (0:ℝ) T, ∀ x, 7*D + M*|evolveN hε hη (base p) t x - n (s+t) x| ≤ ε*ν/2) :
    Comparison ε ν M K T D (evolveX hε hη (base p)) (translates Φ s)
      (evolveN hε hη (base p)) (evolveN hε hη (base (Φ s))) := by
  have hp := positive_evolve hε hη p
  have hm := positive_translate hε hη hc.1 s
  have hZ : Continuous (translates Φ s) :=
    hc.continuous.comp (continuous_const.add continuous_id')
  refine ⟨hν,c.cap,c.tail,hD,translated_field hc.1 s,fun t => c.field (s+t),
    evolveX_cont hε hη p 0 (show (0:ℝ) ∈ Ici 0 from le_rfl),hZ.continuousAt.continuousWithinAt,
    hp.drift hm hε,?_,fun _ => hp.delta hm,hd⟩
  intro t ht
  have hu := hm.unique_shift c.rep ht.1
  refine ⟨c.field _,hp.range t ht.1,hm.range t ht.1,?_,?_,?_⟩
  · intro x
    rw [hu]
    exact (add_le_add (mul_le_mul_of_nonneg_left
      ((field_part _ _).trans (hd t (Ioc_subset_Icc_self ht))) (by norm_num : (0:ℝ) ≤ 7))
      le_rfl).trans (hs t ht x)
  · rw [hu]
    exact c.edge _
  · rw [spatialD,hu]
    exact c.slope _

def SegmentLipschitz (U : Evolution d) (Φ : ℝ → X d) (T L ρ : ℝ) :=
  ∀ (p : X d) s, dist p (Φ s) ≤ ρ →
    ∀ t ∈ Icc (0:ℝ) T, dist (U (base p) t) (Φ (s+t)) ≤ L*dist p (Φ s)

theorem ProfileControl.bulk_time (c : ProfileControl ε ν M K Φ n) (hν : 0 < ν) (s t r : ℝ) :
    bulk ν r (Φ s) (Φ t) ≤ exp (-r)*(2*K*(∫ x, shell d ν x)*|s-t|) := by
  have hrep := c.rep.2.2.2.2
  have hs (u x : ℝ) : HasDerivAt (fun a => n a x) (deriv (fun a => n a x) u) u :=
    ((hrep u (mem_univ _)).2.2.2.2 x).2.differentiableAt.hasDerivAt
  have hh := (shell_int hν d).const_mul (2*K*|s-t| * exp (-r))
  rw [show exp (-r)*(2*K*(∫ x, shell d ν x)*|s-t|) =
    (2*K*|s-t| * exp (-r))*(∫ x, shell d ν x) by ring,← integral_const_mul]
  refine integral_mono_ae (bulk_int _ _ _ _) hh ?_
  filter_upwards [(hrep s (mem_univ _)).1,(hrep t (mem_univ _)).1] with x hx hy
  rw [deltaN,← hx,← hy]
  refine (mul_le_mul_of_nonneg_left (slope_bound (fun u => hs u x) (fun u => c.time u x) t s)
    (cut_pos _ _ _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cut_decay hν.le d r x)
    (mul_nonneg c.tail.le (abs_nonneg (s-t)))]

end Attract

end PeriodicFronts
