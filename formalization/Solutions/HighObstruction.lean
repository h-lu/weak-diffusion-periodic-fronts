module
public import Solutions.HighBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Distance slab tests for both projection orders
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {J L : ℝ}

open Residual

def Clear (J L ρ T a b k : ℝ) : Prop :=
  (2*a+798/1000*L*ρ)*(9997/10000) + (b*k+J*T)^2 < 9997/10000

theorem obstruct (hs : Recur.Peak d w G) (hz : Zone d (G 0) w)
    (hj : ObservedCut.Global d (G 0) w J)
    (he : 2*(TrialFlow.trial d (G 0) w).second ≤
      798/1000*L*ρ*(TrialFlow.trial d (G 0) w).Ni^2)
    (ht : CutCost.tailNorm d (G 0) w ≤ T)
    (ha : First d (G 0) w 0 1 a)
    (hb : Third d (G 0) w 0 1 b) (hb' : 0 ≤ b)
    (hk : |TrialFlow.project d (G 0) w - center d (G 0) w| ≤
      k*(TrialFlow.trial d (G 0) w).No)
    (hh : Clear J L ρ T a b k) : False := by
  have hi := hz.valid.level low_band
  have h₁ : (TrialFlow.trial d (G 0) w).first ≤ a*(TrialFlow.trial d (G 0) w).Ni^2 :=
    Cell.full ha hi.2.le
  have h₂ := charge hz.near hz.valid hz.speed hb hb' hk
  have hm := ObservedCut.necessary (a := 2*a+798/1000*L*ρ) (k := b*k) hs hj
    (by dsimp only; linarith only [h₁,he,h₂]) ht
  rw [Clear] at hh
  have hu : 0 ≤ 1-(2*a+798/1000*L*ρ) := by
    linarith only [hh,sq_nonneg (b*k+J*T)]
  linarith only [hm,hh,mul_le_mul_of_nonneg_left hz.budget hu]

theorem exclude (hs : Recur.Peak d w G) (hc : Limits d (G 0) w X H s J c)
    (hl : 0 ≤ L) (hh : X/4+1/60 ≤ L^2)
    (hv : 0 ≤ v) (hx : 6+v ≤ distance ((G 0).z sLow))
    (hr : ρ ∈ Icc (0:ℝ) 1) (ht : 85/10000 ≤ ρ*cubic v)
    (hT : 0 ≤ T) (hu : ρ*(113+119*ρ) ≤ 8*T^2)
    (hb : Block d (G 0) w H 0 1 a b) (hb' : 0 ≤ b)
    (h₁ : Clear J L ρ T a b (27/100)) (h₂ : Clear J L ρ T (H*b) b (9/5)) : False := by
  have hz := hc.zone
  obtain ⟨he,hf⟩ := hz.radii hv hx hr ht
  have hw := hz.second he hf hl (by linarith only [hc.limit,hh])
  have hg := tail hs he hT hu
  rcases le_or_gt (TrialFlow.project d (G 0) w) (center d (G 0) w) with hp|hp
  · exact obstruct hs hz hc.bound hw hg hb.basic hb.bill hb' (hz.low_jump hp) h₁
  exact obstruct hs hz hc.bound hw hg (hb.upper hp) hb.bill hb' (jump hs hz.far) h₂

end HighZone

end PeriodicFronts
