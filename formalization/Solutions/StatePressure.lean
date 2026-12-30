module
public import Solutions.OffsetSensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure on the closed interval of density levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def stateP (p : X d) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ openLevels then 1 / stateV p y else 0

def stateZ (p : X d) := stateLevel p |d|
def scaledDrift (ε : ℝ) (p : X d) := - F (stateField p) / (2 * ε)
def pressureRatio (p : X d) (y : ℝ) := stateP p y / B y

theorem stateP_eq (p : X d) (hy : y ∈ openLevels) : stateP p y = 1 / stateV p y := by
  simp only [stateP, ite_eq_left hy]

theorem stateP_zero (p : X d) (hy : y ∉ openLevels) : stateP p y = 0 := by
  simp only [stateP, ite_eq_right hy]

theorem scaledDrift_cont (d ε : ℝ) : Continuous (scaledDrift (d := d) ε) :=
  (continuous_const.mul (stateField_cont _)).neg.div_const _

theorem B_le_one (y : ℝ) : B y ≤ 1 := sub_le_self _ (sq_nonneg y)

theorem FullProfile.stateP_eq (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    stateP (Y t) y = inverseSlope (quantile d n) t y := by
  rw [PeriodicFronts.stateP_eq _ hy,h.stateV_eq t hy,inverseSlope]

theorem FullProfile.stateP_smooth (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (stateP (Y t)) y :=
  (h.pressure_smooth t hy).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateP_eq t hz)

theorem FullProfile.stateP_time (h : FullProfile ε Y n) (hε : 0 < ε)
    (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun r => stateP (Y r) y)
      (ε*(stateP (Y t) y)^2*(deriv (deriv (stateP (Y t))) y + 2*scaledDrift ε (Y t))) t := by
  have he : stateP (Y t) =ᶠ[𝓝 y] inverseSlope (quantile d n) t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateP_eq t hz
  have hp := h.slope_pos t hy
  refine (((hasDerivAt_const t (1:ℝ)).fun_div (h.slope_time t hy) hp.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun u => h.stateP_eq u hy)).congr_deriv ?_
  rw [he.deriv.deriv_eq,h.stateP_eq t hy,inverseSlope,scaledDrift]
  change _ = _ * (_ + 2 * (- F (electric Y t) / (2*ε)))
  field_simp
  ring

theorem FullProfile.stateZ_eq (h : FullProfile ε Y n) (t : ℝ) :
    stateZ (Y t) = crossLevel d n t := by
  rw [stateZ,h.stateLevel_eq,crossLevel]

theorem FullProfile.sensor_pressure (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (sensor Y) (2 * ε * (stateP (Y t) (stateZ (Y t)) -
      B (stateZ (Y t)) * scaledDrift ε (Y t))) t := by
  refine (h.sensor_rate hc hε hη t).congr_deriv ?_
  rw [h.stateZ_eq,h.stateP_eq _ (levels_open (h.cross_mem t)),scaledDrift]
  change _ = 2 * ε * (_ - _ * (-F (electric Y t) / (2*ε)))
  field_simp
  ring

namespace Invariant

theorem stateZ_mem (h : Invariant ε η K) (hp : p ∈ K) : stateZ p ∈ levels := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateZ_eq]
  exact hn.cross_mem _

theorem stateV_pos (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    0 < stateV p y := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateV_eq _ hy]
  exact hn.slope_pos _ hy

theorem stateP_pos (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    0 < stateP p y := by
  rw [stateP_eq _ hy]
  exact one_div_pos.mpr (h.stateV_pos hp hy)

theorem pressure_tail (h : Invariant ε η K) (hp : p ∈ K) (hy : y ∈ openLevels) :
    |stateQ p y| * stateP p y ≤ 1 := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateQ_eq,hn.stateP_eq 0 hy,hn.pressure_eq 0 hy]
  let x := quantile d n 0 y
  change |x| * (2 * deriv (n 0) (d+x)) ≤ 1
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hs := slope_symmetric ((hn.space 0).differentiable (by simp)) (hn.symm 0) (-x)
    rw [sub_neg_eq_add] at hs
    rw [abs_of_neg hx,hs]
    linarith only [hn.offset_slope 0 (neg_pos.mpr hx)]
  · simp [hx]
  rw [abs_of_pos hx]
  linarith only [hn.offset_slope 0 hx]


theorem stateLevel_mem (h : Invariant ε η K) (hp : p ∈ K) (x : ℝ) :
    stateLevel p x ∈ openLevels := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [hn.stateLevel_eq]
  exact hn.level_mem _ _

theorem stateP_tendsto (h : Invariant ε η K) {α : Type*} {l : Filter α}
    {P : α → X d} {f : α → ℝ} (hp : p ∈ K) (he : ∀ᶠ i in l, P i ∈ K)
    (hl : Tendsto P l (𝓝 p)) (hf : Tendsto f l (𝓝 y)) :
    Tendsto (fun i => stateP (P i) (f i)) l (𝓝 (stateP p y)) := by
  by_cases hy : y ∈ openLevels
  · have hv := h.stateQ_tendsto hp he hl hy hf
    have hn := (h.stateN_tendsto hp he hl (hv.const_add d)).2
    rw [stateP_eq _ hy,stateV,one_div,one_div,inv_inv]
    refine (hn.const_mul 2).congr' ?_
    filter_upwards [hf.eventually (isOpen_Ioo.mem_nhds hy)] with i hi
    rw [stateP_eq _ hi,stateV,one_div,one_div,inv_inv]
  rw [stateP_zero _ hy]
  have ha (x : ℝ) : Tendsto (fun i => stateLevel (P i) x) l (𝓝 (stateLevel p x)) :=
    ((h.stateN_tendsto hp he hl tendsto_const_nhds).1.const_mul 2).sub_const 1
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  have hh : ∀ᶠ i in l, f i ∈ openLevels → 1/r < |stateQ (P i) (f i)| := by
    rcases le_or_gt y (-1) with hy'|hy'
    · filter_upwards [he,hf.eventually_lt (ha (-(1/r)))
        (hy'.trans_lt (h.stateLevel_mem hp _).1)] with i hi hi' hi''
      have hz := (h.level_inc hi).lt_iff_lt.mp ((h.level_stateQ hi hi'').trans_lt hi')
      exact lt_of_lt_of_le (show 1/r < -stateQ (P i) (f i) by linarith only [hz]) (neg_le_abs _)
    have hb : 1 ≤ y := le_of_not_gt (fun h₀ => hy ⟨hy',h₀⟩)
    filter_upwards [he,(ha (1/r)).eventually_lt hf
      ((h.stateLevel_mem hp _).2.trans_le hb)] with i hi hi' hi''
    exact lt_of_lt_of_le ((h.level_inc hi).lt_iff_lt.mp
      (hi'.trans_eq (h.level_stateQ hi hi'').symm)) (le_abs_self _)
  filter_upwards [hh,he] with i hi hi'
  by_cases hz : f i ∈ openLevels
  · have h₀ := h.stateP_pos hi' hz
    rw [Real.dist_eq,sub_zero,abs_of_pos h₀]
    have hg := (mul_lt_mul_of_pos_right (hi hz) h₀).trans_le (h.pressure_tail hi' hz)
    rwa [one_div,inv_mul_lt_iff₀ hr,mul_one] at hg
  rwa [stateP_zero _ hz,dist_self]

theorem stateP_cont (h : Invariant ε η K) :
    ContinuousOn (Function.uncurry stateP) (K ×ˢ (univ : Set ℝ)) := by
  rintro ⟨p,y⟩ ⟨hp,_⟩
  refine h.stateP_tendsto hp ?_ continuous_fst.continuousWithinAt continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hz.1

end Invariant
end PeriodicFronts

