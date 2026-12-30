module
public import Solutions.ScalarWalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform upper slab on all compact invariant sets
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η ρ T b s : ℝ} {K : Set (X d)} {p : X d}

def scaleBound (d : ℝ) := floorS d + 4*|d| + 20
def separation (d ρ : ℝ) := ρ / (10*scaleBound d)

theorem floor_nn (d : ℝ) : 0 ≤ floorS d := mul_nonneg (by norm_num) (le_max_right _ _)

theorem scale_large (d : ℝ) : 20 ≤ scaleBound d := by
  unfold scaleBound
  linarith [floor_nn d,abs_nonneg d]

theorem scale_pos (d : ℝ) : 0 < scaleBound d := lt_of_lt_of_le (by norm_num) (scale_large d)

theorem separation_pos (d : ℝ) (hρ : 0 < ρ) : 0 < separation d ρ :=
  div_pos hρ (mul_pos (by norm_num) (scale_pos d))

theorem separated (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b)
    (hs : T ≤ s + 13*ρ) (hS : floorS d + ρ ≤ s)
    (hm : s-floorS d ≤ 10*(T+4*|d|)*b) : separation d ρ ≤ b := by
  have hh : ρ*(T+4*|d|) ≤ (s-floorS d)*scaleBound d := by
    have h₀ := mul_le_mul_of_nonneg_left hs hρ.le
    have h₁ := mul_le_mul_of_nonneg_right hρ' (show 0 ≤ s-floorS d by linarith)
    have h₂ := mul_le_mul_of_nonneg_right (show ρ ≤ s-floorS d by linarith)
      (show 0 ≤ floorS d + 4*|d| + 19 by have := floor_nn d; positivity)
    unfold scaleBound
    linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left hρ' hρ.le,hρ]
  unfold separation
  rw [div_le_iff₀ (mul_pos (by norm_num) (scale_pos d))]
  apply le_of_mul_le_mul_left _ (show 0 < s-floorS d by linarith)
  linarith only [mul_le_mul_of_nonneg_left hm hρ.le,mul_le_mul_of_nonneg_left hh hb.le]

def upperTilt (ρ : ℝ) (p : X d) :=
  offsetSensor ρ p + ρ*(max (stateField p - eL) 0)^2

theorem Invariant.upper_gap (h : Invariant ε η K) (hρ : 0 ≤ ρ) (hp : p ∈ K) :
    stateSensor p - 4*ρ ≤ upperTilt ρ p ∧
    upperTilt ρ p ≤ offsetSensor ρ p + 9*ρ ∧ offsetSensor ρ p ≤ stateSensor p := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  have he : max (stateField (Y 0) - eL) 0 ≤ 3 :=
    max_le (by linarith [h.electric_upper hp,el_bound.1]) (by norm_num)
  have hu := pow_le_pow_left₀ (le_max_right _ _) he 2
  have hv := hn.offset_gap hρ 0
  refine ⟨hv.1.trans (le_add_of_nonneg_right (mul_nonneg hρ (sq_nonneg _))),?_,hv.2⟩
  unfold upperTilt
  linarith only [mul_le_mul_of_nonneg_left hu hρ]

theorem Invariant.upper_slab (h : Invariant ε η K) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hε : 4*ε < ρ*separation d ρ) (hη : 500*η < ρ^2) (hp : p ∈ K) :
    stateSensor p ≤ max sHigh (floorS d) + 20*ρ := by
  obtain ⟨M,hM,hm⟩ := h.compact.exists_isMaxOn ⟨p,hp⟩ (stateSensor_cont _).continuousOn
  refine (show stateSensor p ≤ stateSensor M from hm hp).trans ?_
  by_contra! hmax
  have ht : ContinuousOn (upperTilt ρ) K := (h.offset_cont ρ).add (continuousOn_const.mul
    ((((stateField_cont _).sub continuous_const).max continuous_const).pow 2).continuousOn)
  obtain ⟨q,hq,hq'⟩ := h.compact.exists_isMaxOn ⟨p,hp⟩ ht
  have hu := (h.upper_gap hρ.le hM).1.trans (show upperTilt ρ M ≤ upperTilt ρ q from hq' hM)
  obtain ⟨_,he,hs⟩ := h.upper_gap hρ.le hq
  have hH (r : X d) (hr : r ∈ K) : stateR r ≤ stateSensor M + 4*|d| :=
    (h.radius_bound hr).trans (add_le_add (hm hr) le_rfl)
  obtain ⟨Y,hy,rfl⟩ := h.through _ hq
  obtain ⟨b,P,hb,hg,_,hP,hd⟩ := h.offset_deriv hy 0 hρ.le
    (show 0 < |d|+ρ by positivity) hH
  have hsep := separated hρ hρ' hb.1 (by linarith only [hu,he])
    (by linarith only [hu,he,hmax,le_max_right sHigh (floorS d),hρ]) hg
  have hp' : P < b/2 := by
    refine hP.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    linarith only [hε,mul_le_mul_of_nonneg_left hsep hρ.le,mul_nonneg hb.1.le (abs_nonneg d)]
  have hs' : sHigh+ρ ≤ sensor Y 0 := by
    change _ ≤ stateSensor (Y 0)
    linarith only [hu,he,hs,hmax,le_max_left sHigh (floorS d),hρ]
  have hn := upper_tilt_negative hρ h.relax hη (h.electric_upper hq) hs' hb
    (by linarith [hb.2]) hp'
  have hh : IsLocalMax (upperTilt ρ ∘ Y) 0 :=
    Eventually.of_forall fun t => hq' (hy.2 t).1
  have hv := ((cut_square _).comp 0 ((hy.1.field_deriv 0).sub_const eL)).const_mul ρ
  exact hn.ne (hh.hasDerivAt_eq_zero (hd.fun_add hv))

end PeriodicFronts
