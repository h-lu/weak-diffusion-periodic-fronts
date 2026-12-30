module
public import Solutions.LevelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An early time with controlled central pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def testLevel : ℝ := 99/100

theorem test_mem : testLevel ∈ levels := by norm_num [levels,testLevel]
theorem test_open : testLevel ∈ openLevels := levels_open test_mem
theorem test_B : B testLevel = 199/10000 := by norm_num [B,testLevel]

theorem FullProfile.stateV_reflect (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    stateV (Y t) (-y) = stateV (Y t) y := by
  rw [stateV,stateV,h.stateN_eq,h.stateQ_eq,h.quantile_odd _ hy,← sub_eq_add_neg]
  rw [slope_symmetric ((h.space t).differentiable (by simp)) (h.symm _)]

theorem FullProfile.stateV_min (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    stateV (Y t) 0 ≤ stateV (Y t) y := by
  have ha : |y| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hy⟩
  have hb : stateV (Y t) |y| = stateV (Y t) y := by
    rcases le_total 0 y with h₀|h₀
    · rw [abs_of_nonneg h₀]
    rw [abs_of_nonpos h₀,h.stateV_reflect _ hy]
  rw [← hb,h.stateV_eq _ (levels_open ha),h.stateV_eq _ (levels_open zero_level)]
  exact h.slope_mono t zero_level ha (abs_nonneg _)

theorem stateR_zero (p : X 0) : stateR p = stateSensor p := by
  rw [stateR,cumulative_zero,stateSensor]
  ring

theorem Invariant.test_pressure {K : Set (X 0)} (h : Invariant ε η K)
    (hr : ∀ p ∈ K, stateR p ∈ Icc (2:ℝ) 4) {p : X 0} (hp : p ∈ K) :
    stateP p testLevel ≤ 4 ∧ 1/4 ≤ stateV p testLevel := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  have hh := h.offset_sep (fun q hq => (hr q hq).2) hp hn
    (by norm_num : (0:ℝ) ≤ 1/4)
  have ha := hn.offset_gap (by norm_num : (0:ℝ) ≤ 1/4) 0
  have hb := (hr _ hp).1
  rw [stateR_zero] at hb
  change 2 ≤ sensor Y 0 at hb
  norm_num [floorS] at hh
  have hx : 1/4 ≤ stateQ (Y 0) testLevel := by
    apply (h.level_inc hp).le_iff_le.mp
    rw [h.level_stateQ hp test_open,hn.stateLevel_eq]
    unfold B at hh
    unfold testLevel
    by_contra! hu
    nlinarith only [ha.1,hb,hh,hu]
  have hg := h.pressure_tail hp test_open
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hx)] at hg
  have hv : stateP (Y 0) testLevel ≤ 4 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hx (h.stateP_pos hp test_open).le]
  refine ⟨hv,?_⟩
  rw [stateP_eq _ test_open,div_le_iff₀ (h.stateV_pos hp test_open)] at hv
  linarith only [hv]

theorem Invariant.early_centre (h : Invariant ε η K) (hY : CompleteIn ε η K Y)
    (hn : FullProfile ε Y n) (hr : ∀ p ∈ K, stateR p ≤ 4)
    (hp : ∀ p ∈ K, stateP p testLevel ≤ 4) (t : ℝ) :
    ∃ a ≤ t, 1/500 ≤ stateV (Y a) 0 := by
  let f (s : ℝ) := B testLevel * stateR (Y s) - levelCost (Y s) testLevel
  have hd (s : ℝ) : HasDerivAt f
      (2*ε*(B testLevel * stateP (Y s) 0 - stateP (Y s) testLevel)) s := by
    refine (((hn.radius_deriv hY.1 h.visc h.relax s).const_mul (B testLevel)).fun_sub
      (hn.cost_deriv hY.1 h.visc h.relax s test_open)).congr_deriv ?_
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hb (s : ℝ) : f s ∈ Icc (-4:ℝ) 4 := by
    have hh := hr _ (hY.2 s).1
    have hv := hn.cost_nonneg s test_mem
    have hu := hn.cost_upper s test_open
    unfold f
    rw [test_B]
    constructor <;> linarith only [hh,hv,hu]
  by_contra! he
  have hε := h.visc
  have hi : t-10/ε < t := sub_lt_self _ (by positivity)
  have ha := rate_lower hi hc.continuousOn (H := ε) fun s hs => by
    have hm := he s hs.2.le
    have hu : 500 ≤ stateP (Y s) 0 := by
      rw [stateP_eq _ (levels_open zero_level),le_div_iff₀
        (h.stateV_pos (hY.2 s).1 (levels_open zero_level))]
      linarith only [hm]
    refine ⟨_,hd s,?_⟩
    rw [test_B]
    linarith only [hε,mul_le_mul_of_nonneg_left hu hε.le,
      mul_le_mul_of_nonneg_left (hp _ (hY.2 s).1) hε.le]
  rw [sub_sub_cancel,mul_div_cancel₀ _ hε.ne'] at ha
  linarith only [ha,(hb t).2,(hb (t-10/ε)).1]

end PeriodicFronts

