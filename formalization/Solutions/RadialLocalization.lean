module
public import Solutions.RadialRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both contact points stay in one fixed compact interval independently of the penalty
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

namespace Reference
variable (h : Reference d k M w f)
include h

theorem localize :
    ∃ C : ℝ, 0 < C ∧ ∃ b ∈ levels, ∀ (g : Shape) (x y m l δ : ℝ),
      Site d k M w f g x m → Site d k M w f g y l →
      Slide k M δ g f x m → Slide k M δ f g y (-l) →
      0 < δ → 0 ≤ radialRate g w x - radialRate g w y + δ →
      x ∈ Icc 0 b ∧ y ∈ Icc 0 b ∧
      correction f g w y l - correction f g w x m ≤ C*δ := by
  obtain ⟨L,hL,hl⟩ := h.global_bound
  obtain ⟨b,hb,he⟩ := h.edge_bound (show 0 < L+2 by linarith)
  refine ⟨2*L+1,by positivity,b,hb,?_⟩
  intro g x y m l δ p q hp hq hδ ht
  have hx : ResidualAt k f g w x m L := hl x g m p
  have hy : ResidualAt k f g w y l L := hl y g l q
  refine ⟨⟨p.level.1,?_⟩,⟨q.level.1,?_⟩,?_⟩
  · by_contra! hu
    have hx' : ResidualAt k f g w x m (-(L+2)) := he x hu g m p
    linarith only [hδ,ht,p.upper_estimate hp hδ hx',q.lower_estimate hq hδ hy]
  · by_contra! hu
    have hy' : ResidualAt k f g w y l (-(L+2)) := he y hu g l q
    linarith only [hδ,ht,p.upper_estimate hp hδ hx,q.lower_estimate hq hδ hy']
  linarith only [ht,p.upper_rate hp hδ hx,q.lower_rate hq hδ hy]

end Reference

end Radial

end PeriodicFronts
