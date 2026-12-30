module
public import Solutions.CostContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parameter and observation bounds for launches from the left section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C r a b : ℝ} {P : ℝ → D d}

def launchGap (d C r : ℝ) := (r/(scaleBound d+C))^2

structure Launch (ε η d C r : ℝ) : Prop where
  size : DoorSize r
  box : FastBox ε η r
  margin : floorS d + 28*r ≤ sLow
  wall : 4*scaleBound d < C
  small : 4*ε < r * launchGap d C r

structure Outgoing (ε η C r : ℝ) (P : ℝ → D d) : Prop extends Forward ε η P where
  parameters : Launch ε η d C r
  electric : field (P 0) = jMinus
  sensor : observe (P 0) ∈ Icc (sHigh-20*r) (sHigh+20*r)
  initial : CostWall (P 0) C

theorem SectionData.outgoing {M : ℝ} (hp : SectionData M C (20*r) p)
    (hε : 0 < ε) (hη : 0 < η) (hb : Launch ε η d C r) :
    Outgoing ε η C r (evolveD hε hη p) :=
  ⟨hp.front.forward hε hη,hb,by rw [evolveD_zero,hp.electric],
    by rw [evolveD_zero];exact hp.sensor,by rw [evolveD_zero];exact hp.wall⟩

theorem Front.slope_offset (hp : Front p) (hx : 0 < x) :
    2*x*deriv (frontN p) (d+x) ≤ 1 := by
  have hh := lt_add_of_pos_right d hx
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ hh hp.diff.continuous.continuousOn
    hp.diff.differentiableOn
  have hb := hp.order (z-d) x (by rw [abs_of_pos (sub_pos.mpr hz.1)];linarith only [hz.2])
  rw [add_sub_cancel,he,add_sub_cancel_left,hp.half,le_div_iff₀ hx] at hb
  linarith only [hb,(hp.interior (d+x)).2]

def farSensor (r : ℝ) (p : D d) := floorS d + frontTail p (|d|+r)

theorem Front.far_gap (hp : Front p) (hr : 0 ≤ r) :
    observe p - 4*r ≤ farSensor r p ∧ farSensor r p ≤ observe p := by
  have he := slope_bound hp.tail_deriv (C := 4) (fun x => by
    rw [abs_mul,abs_neg,abs_of_pos (hp.interior _).1,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [(hp.interior (d-x)).2]) |d| (|d|+r)
  rw [add_sub_cancel_left,abs_of_nonneg hr,hp.tail_observe] at he
  have hm := hp.tail_anti (le_add_of_nonneg_right (a := |d|) hr)
  rw [hp.tail_observe] at hm
  unfold farSensor
  constructor <;> linarith only [hm,(abs_le.mp he).1]

theorem Forward.far_cont (h : Forward ε η P) (r : ℝ) : Continuous (farSensor r ∘ P) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := (tendsto_iff_dist_tendsto_zero.mp (h.cont.tendsto t)).const_mul 8
  rw [mul_zero] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hd)
  intro s
  simp only [Function.comp_apply,farSensor,Real.dist_eq,add_sub_add_left_eq_sub]
  exact (h.front s).tail_dist (h.front t) _

theorem Forward.far_time (h : Forward ε η P) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (farSensor r ∘ P) (cutFlux ε (P t) (|d|+r)) t :=
  (h.tail_time ht _).const_add _

namespace Launch

theorem pos (h : Launch ε η d C r) : 0 < C := by linarith only [h.wall,scale_pos d]

theorem gap_pos (h : Launch ε η d C r) : 0 < launchGap d C r :=
  pow_pos (div_pos h.size.pos (add_pos (scale_pos d) h.pos)) _

theorem radius (h : Launch ε η d C r) (hp : Front p) (hs : observe p ≤ sHigh+40*r) :
    frontR p ≤ scaleBound d := by
  unfold scaleBound
  linarith only [hp.R_bound,hs,high_bound,h.size.small,floor_nn d]

theorem level_gap (h : Launch ε η d C r) (hp : Front p) (hw : CostWall p C)
    (hs : observe p ≤ sHigh+40*r) (hx : 0 ≤ x) (hb : r ≤ frontTail p x) :
    launchGap d C r ≤ B (frontLevel p x) := by
  have hy := hp.level_right hx
  have hc := hp.cost_bound hw (h.radius hp hs) hy
  rw [frontCost,hp.Q_level] at hc
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sub_nonneg.mpr hy.2.le)) hx
  have he : r / (scaleBound d+C) ≤ arcWeight (frontLevel p x) :=
    (div_le_iff₀ (add_pos (scale_pos d) h.pos)).mpr (by linarith only [hc,hb,hn])
  rw [← arcWeight_sq (hp.level_mem x)]
  exact pow_le_pow_left₀ (div_pos h.size.pos (add_pos (scale_pos d) h.pos)).le he _

theorem far_correction (h : Launch ε η d C r) (hε : 0 < ε) (hp : Front p) :
    4*ε*deriv (frontN p) (d+(|d|+r)) < launchGap d C r/2 := by
  have hx : 0 < |d|+r := add_pos_of_nonneg_of_pos (abs_nonneg _) h.size.pos
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [mul_le_mul_of_nonneg_left (hp.slope_offset hx) hε.le,h.small,
    mul_nonneg (abs_nonneg d) h.gap_pos.le]

end Launch
end PeriodicFronts

