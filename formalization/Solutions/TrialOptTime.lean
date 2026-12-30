module
public import Solutions.TrialMovingWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the optimized integral including contact with the width constraint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem opt_time (hn : Near d) (h : SampleLimit A W k M G) (hw : Speed w) (hp : 0 < p)
    (hy : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => optValue d (path G u) w p y) (optRate d (path G t) w p y) t := by
  have g := path_curve h hw
  let Z := fun u => optWidth d (path G u) w p y
  let S := Ioc 0 (capLength d)
  have hm (u : ℝ) : Z u ∈ S := opt_mem hn (g.valid u) hw hp hy.2
  have hz : Continuous Z :=
    continuousOn_univ.mp (path_width hn h hw (R := id) (P := fun _ => p)
      continuousOn_id continuousOn_const (fun _ _ => hp) hy)
  have hc : ContinuousOn (fun u : ℝ × ℝ => cutRate (path G u.1) w p y u.2) (plane S) :=
    path_cutRate h hw (S := plane S) continuous_fst.continuousOn continuousOn_const
      continuous_snd.continuousOn (fun _ _ => hp) (fun _ he => he.2.1) hy
  have he := Moving.envelope (F := fun u l => -cutValue d (path G u) w p y l)
    (D := fun u l => -cutRate (path G u) w p y l) (R := fun u => -optValue d (path G u) w p y)
    (S := S) (fun u _ hl => (cut_time h hw hn.low hp hy u hl.1).neg)
    hc.neg hz hm (fun u v => by
      have hb := cut_maximal hn (g.valid v) hw hp hy (hm u)
      change -optValue d (path G v) w p y - -optValue d (path G u) w p y ≤
        -cutValue d (path G v) w p y (Z u) - -optValue d (path G u) w p y
      linarith only [hb]) t
  exact (he.neg.congr_of_eventuallyEq (Eventually.of_forall fun u =>
    (neg_neg (optValue d (path G u) w p y)).symm)).congr_deriv (neg_neg _)

end TrialFlow

end PeriodicFronts
