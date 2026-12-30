module
public import Solutions.PassSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of the physical observation velocities without equal shapes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

def size (P Q : Leg d) (t u : ℝ) :=
  levelSize weight (fun x => centered Q.Q u x-centered P.Q t x)

namespace Frame
variable (a : Frame k K ε η P) (b' : Frame k K ε η Q) (hi : Side i)
include a b'

theorem finite (t u : ℝ) :
    SizeFinite weight (fun x => centered Q.Q u x-centered P.Q t x) ∧
      size P Q t u ≤ 2*K*(1/weight)+2*K := by
  have h := difference weight_mem.1 (b'.read u).data (b'.read u).reg (a.read t).data (a.read t).reg
  exact ⟨h.1.finite,h.2⟩

theorem size_nn (t u : ℝ) : 0 ≤ size P Q t u := Mix.size_nonneg (a.finite b' t u).1

include hi

theorem compare (hm : size P Q t u ≤ M) :
    |shift Q.Q u-shift P.Q t| + |B (Q.z u)-B (P.z t)| +
      |inverseSlope Q.Q u (Q.z u) - inverseSlope P.Q t (P.z t)| ≤
        viewC k K*(|(arc i Q).z u - (arc i P).z t|+M) := by
  have h := (b'.read u).compare (a.read t) hm
  rw [centered,centered,sub_add_cancel,sub_add_cancel] at h
  rw [z_gap hi]
  exact h

theorem shifted (hm : size P Q t u ≤ M) :
    |shift P.Q t-shift Q.Q u| ≤ viewC k K*(|(arc i Q).z u - (arc i P).z t|+M) := by
  rw [abs_sub_comm]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (a.compare b' hi hm))

theorem drivers (he : 0 < ε) (hu : ε ≤ 1) (hm : size P Q t u ≤ M) :
    Drivers (k/2) (14*viewC k K) M (arc i P) (arc i Q) t u := by
  have hz := (b'.read u).data
  refine ⟨7*B (Q.z u),⟨by linarith only [hz.pos,hz.cut],by
    linarith only [B_le_one (Q.z u)]⟩,?_⟩
  have hv := a.compare b' hi hm
  let x := (arc i P).x t + 3*i/50
  let y := B (Q.z u)-B (P.z t)
  let p := inverseSlope Q.Q u (Q.z u)-inverseSlope P.Q t (P.z t)
  have hxy : |-7*y*x| ≤ 14*|y| := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 7)]
    have hh : |x| ≤ 2 := a.line hi t
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg y)]
  have hp : |2*ε*i*p| ≤ 2*|p| := by
    rw [abs_mul,abs_mul,hi.abs_eq,mul_one,abs_of_pos (show 0 < 2*ε by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _)
  rw [a.velocity hi,b'.velocity hi]
  have heq : -7*B (Q.z u)*((arc i Q).x u+3*i/50)+2*ε*i*inverseSlope Q.Q u (Q.z u) -
      (-7*B (P.z t)*((arc i P).x t+3*i/50)+2*ε*i*inverseSlope P.Q t (P.z t)) +
      7*B (Q.z u)*((arc i Q).x u-(arc i P).x t) = -7*y*x + 2*ε*i*p := by
    unfold x y p
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  change |shift Q.Q u-shift P.Q t|+|y|+|p| ≤ _ at hv
  linarith only [hxy,hp,hv,abs_nonneg p,abs_nonneg (shift Q.Q u-shift P.Q t)]

end Frame

def Ready (d : ℝ) (W : Window) (k K ε η : ℝ) : Prop :=
  Fits d W k K ε η ∧ 0 < ε ∧ ε ≤ 1 ∧ ε ≤ k^2/4 ∧ 0 < η ∧ W.error ε η ≤ 1/10

theorem ready_both (hs : floorS d < sLow) (W V : Window) :
    ∃ k K : ℝ, 0 < k ∧ k ≤ 1 ∧ 0 < K ∧ Small fun ε η =>
      Ready d W k K ε η ∧ Ready d V k K ε η := by
  obtain ⟨k,K,hk,hu,hK,h⟩ := fit_both hs W V
  refine ⟨k,K,hk,hu,hK,small_iff.mpr ?_⟩
  filter_upwards [h.ev,positive_params,visc_zero.eventually_lt_const one_pos,
    visc_zero.eventually_lt_const (by positivity : 0 < k^2/4),
    (W.small (1/10) (by norm_num)).ev,(V.small (1/10) (by norm_num)).ev]
    with p h₀ hp he hs hw hv
  exact ⟨⟨h₀.1,hp.1,he.le,hs.le,hp.2,hw.2.le⟩,⟨h₀.2,hp.1,he.le,hs.le,hp.2,hv.2.le⟩⟩

theorem Ready.frame (h : Ready d W k K ε η) (hp : P.On W ε η i) : Frame k K ε η P :=
  h.1 _ hp.1 hp.2.1

theorem Ready.run (h : Ready d W k K ε η) (hp : P.On W ε η i) :
    Run (k/2) η (arc i P) :=
  (h.frame hp).run (side_of_on hp) h.2.1 h.2.2.2.1 h.2.2.2.2.1 (sections hp h.2.2.2.2.2)

end Passage

end PeriodicFronts
