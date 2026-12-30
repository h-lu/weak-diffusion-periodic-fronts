module
public import Solutions.SlopeCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Moving the observation a fixed distance into the exterior

At offset ρ the loss of measured mass is at most 4ρ and concavity
bounds the viscous correction by 2ε/ρ even at d = 0. This allows
pointwise barrier arguments for the scalar excursions.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t y H ρ : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p : X d}

def offsetSensor (ρ : ℝ) (q : X d) := floorS d + 4 * cumulative q (d-(|d|+ρ))

theorem FullProfile.offset_zero (h : FullProfile ε Y n) (t : ℝ) :
    offsetSensor 0 (Y t) = sensor Y t := by
  rw [offsetSensor,add_zero,h.cumulative_eq]
  linarith only [h.anchor_floor t]

theorem FullProfile.offset_gap (h : FullProfile ε Y n) (hρ : 0 ≤ ρ) (t : ℝ) :
    sensor Y t - 4*ρ ≤ offsetSensor ρ (Y t) ∧ offsetSensor ρ (Y t) ≤ sensor Y t := by
  let f := cumulative (Y t)
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun z => (h.cumulative_space t z).differentiableAt) (fun z => by
      unfold f; rw [(h.cumulative_space t z).deriv]; exact (h.interior t z).1.le)
  have he := slope_bound (h.cumulative_space t) (C := 1)
    (fun z => (abs_of_pos (h.interior t z).1).le.trans (h.interior t z).2.le)
    (d-(|d|+ρ)) (d-|d|)
  rw [show d-|d|-(d-(|d|+ρ)) = ρ by ring,abs_of_nonneg hρ,one_mul] at he
  rw [← h.offset_zero t,offsetSensor,offsetSensor,add_zero]
  have h₁ := hm (show d-(|d|+ρ) ≤ d-|d| by linarith)
  unfold f at h₁
  constructor <;> linarith only [h₁,(abs_le.mp he).2]

theorem FullProfile.offset_rate (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (ρ t : ℝ) :
    let x := |d|+ρ
    HasDerivAt (offsetSensor ρ ∘ Y)
      (B (levelFn d n t x)*F (electric Y t) + 4*ε*deriv (n t) (d+x)) t := by
  intro x
  refine (((h.cumulative_time hc hε hη t (d-x)).const_mul 4).const_add
    (floorS d)).congr_deriv ?_
  rw [h.symm,slope_symmetric ((h.space t).differentiable (by simp)) (h.symm t),B,levelFn]
  ring

theorem FullProfile.offset_slope (h : FullProfile ε Y n) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    2*x*deriv (n t) (d+x) ≤ 1 := by
  have hc : ContDiff ℝ 1 (deriv (n t)) :=
    (h.classical.2.2.2.2 _ (mem_univ t)).2.1.deriv'
  have ha : AntitoneOn (deriv (n t)) (Ici d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuous.continuousOn
      (hc.differentiable one_ne_zero).differentiableOn
    rw [interior_Ici]
    intro z hz
    simpa only [add_sub_cancel] using h.concave t (z-d) (sub_pos.mpr hz)
  have hh := lt_add_of_pos_right d hx
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ hh (h.space t).continuous.continuousOn
    ((h.space t).differentiable (by simp)).differentiableOn
  have hb := ha hz.1.le hh.le hz.2.le
  rw [he,add_sub_cancel_left,h.half,le_div_iff₀ hx] at hb
  linarith only [hb,(h.interior t (d+x)).2]

theorem FullProfile.offset_mass (h : FullProfile ε Y n) (t : ℝ) (hρ : 0 ≤ ρ) :
    let z := levelFn d n t (|d|+ρ)
    z ∈ levels ∧ offsetSensor ρ (Y t) - floorS d =
      2 * ∫ y in Ico z 1, (1-y)*Plan.slope (quantile d n) t y := by
  intro z
  have hz : z ∈ levels := ⟨(h.level_zero t).symm.le.trans
    ((h.level_inc t).monotone (add_nonneg (abs_nonneg d) hρ)),(h.level_mem _ _).2⟩
  refine ⟨hz,?_⟩
  rw [(h.weighted_slope_integral t hz).2,leftPrimitive,offsetSensor,h.cumulative_eq]
  unfold z
  rw [h.quantile_level]
  ring

theorem Invariant.radius_bound (h : Invariant ε η K) (hp : p ∈ K) :
    stateR p ≤ stateSensor p + 4*|d| := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  rw [stateR,hn.cumulative_eq,sensor,stateSensor]
  have hh := anchored_le (hn.space 0).continuous (fun z =>
    ⟨(hn.interior 0 z).1.le,(hn.interior 0 z).2.le⟩) d
  linarith only [(abs_le.mp hh).2]

theorem Invariant.offset_cont (h : Invariant ε η K) (ρ : ℝ) : ContinuousOn (offsetSensor ρ) K := by
  intro p hp
  apply Tendsto.const_add
  apply Tendsto.const_mul
  have hd := (tendsto_iff_dist_tendsto_zero.mp
    ((continuous_base _).continuousWithinAt (x := p) (s := K))).const_mul 2
  rw [mul_zero] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.dist_eq]
  exact h.cumulative_dist hq hp _

theorem Invariant.offset_sep (h : Invariant ε η K) (hH : ∀ q ∈ K, stateR q ≤ H)
    (hp : Y t ∈ K) (hn : FullProfile ε Y n) (hρ : 0 ≤ ρ) :
    offsetSensor ρ (Y t) - floorS d ≤
      10 * H * B (levelFn d n t (|d|+ρ)) := by
  let z := levelFn d n t (|d|+ρ)
  obtain ⟨hz,he⟩ := hn.offset_mass t hρ
  have hz' : z ∈ levels := hz
  have hu : 0 < H := lt_of_lt_of_le (by rw [hn.stateR_eq]; exact hn.shift_pos t) (hH _ hp)
  have hi := setIntegral_mono_on (hn.weighted_slope_integral t hz').1
    (integrableOn_const (C := 5*H) measure_Ico_lt_top.ne) measurableSet_Ico
    (fun y hy => by
      have hy' : y ∈ levels := ⟨hz'.1.trans hy.1,hy.2⟩
      have hl := levels_open hy'
      have hv := h.weighted_slope_bound hH hp hl
      rw [hn.stateV_eq t hl] at hv
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (hn.slope_pos t hl).le) hv
      unfold B
      nlinarith [hy'.1,hy'.2])
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr hz'.2.le)] at hi
  rw [he]
  change 2 * (∫ y in Ico z 1, _) ≤ 10*H*B z
  have hzB : 1-z ≤ B z := by unfold B; nlinarith [hz'.1,hz'.2]
  linarith only [hi,mul_le_mul_of_nonneg_left hzB hu.le]

theorem Invariant.sensor_sep (h : Invariant ε η K) (hH : ∀ q ∈ K, stateR q ≤ H)
    (hp : Y t ∈ K) (hn : FullProfile ε Y n) :
    sensor Y t - floorS d ≤ 10 * H * B (crossLevel d n t) := by
  simpa only [hn.offset_zero,add_zero,crossLevel] using h.offset_sep hH hp hn le_rfl

theorem Invariant.offset_deriv (h : Invariant ε η K)
    (hc : CompleteIn ε η K Y) (t : ℝ) (hρ : 0 ≤ ρ) (hx : 0 < |d|+ρ)
    (hH : ∀ q ∈ K, stateR q ≤ H) :
    ∃ b P : ℝ, b ∈ Ioc (0:ℝ) 1 ∧
      offsetSensor ρ (Y t) - floorS d ≤ 10*H*b ∧
      0 < P ∧
      P ≤ 2*ε / (|d|+ρ) ∧ HasDerivAt (offsetSensor ρ ∘ Y) (b*F (electric Y t)+P) t := by
  obtain ⟨n,hn⟩ := hc.fullProfile h.visc h.relax
  have hε := h.visc
  refine ⟨_,_,⟨B_pos (hn.level_mem _ _),sub_le_self _ (sq_nonneg _)⟩,
    h.offset_sep hH (hc.2 t).1 hn hρ,?_,?_,hn.offset_rate hc.1 h.visc h.relax ρ t⟩
  · have := hn.pos t (d+(|d|+ρ))
    positivity
  rw [le_div_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left (hn.offset_slope t hx) hε.le]

end PeriodicFronts
