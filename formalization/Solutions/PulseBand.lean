module
public import Solutions.PulseBarrier
public import Solutions.PressureWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform central slope and far-field bounds on every regular physical orbit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {r S M : ℝ}

theorem profile_of_periodic (hε : 0 < ε) (hη : 0 < η) (hY : RegularPeriodic ε η Y) :
    ∃ n, FullProfile ε Y n := by
  have hc : CompleteIn ε η (range Y) Y :=
    ⟨hY.1,fun t => ⟨mem_range_self t,hY.rigid hε hη t⟩⟩
  exact hc.fullProfile hε hη

theorem centre_lip (q p : D d) : |centre q-centre p| ≤ 8*dist q p := by
  unfold centre
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [anchor_dist q p d,observe_dist q p]

theorem centre_shift (hn : FullProfile ε Y n) (t : ℝ) :
    centre (base (Y t)) = shift (quantile d n) t := by
  rw [centre,hn.shift_eq,centredMass,Function.comp_apply]
  congr 2
  exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (hn.version t).symm)

theorem tail_mass (hn : FullProfile ε Y n) (t : ℝ) (hr : 0 < r) :
    4*r*n t (d-r) ≤ centre (base (Y t)) := by
  have hd := anchored_deriv (hn.space t).continuous
  have hm : Monotone (anchored (n t)) := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      exact (hn.interior t x).1.le
  have hl := le_of_tendsto (hn.anchor_left t)
    ((eventually_le_atBot (d-r)).mono fun _ hz => hm hz)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (anchored (n t)) (n t)
    (show d-r < d by linarith) (fun _ _ => (hd _).continuousAt.continuousWithinAt)
    (fun _ _ => hd _)
  rw [sub_sub_cancel] at he
  have hi := (le_div_iff₀ hr).mp (((hn.inc t) hz.1).le.trans he.le)
  rw [centre_shift hn,hn.shift_eq,centredMass,Function.comp_apply]
  unfold sensor at hl
  linarith only [hl,hi]

/-- Uniform scale of the entire orbit, independent of phase. -/
structure Band (Y : ℝ → X d) (n : ST) (M : ℝ) : Prop where
  large : 1 ≤ M
  field : ∀ t, |electric Y t| ≤ M
  mass : ∀ t, |centre (base (Y t))| ≤ M
  slope : ∀ t, 1 ≤ 2*M*deriv (n t) d

theorem band_of_periodic (hY : RegularPeriodic ε η Y) (hn : FullProfile ε Y n) :
    ∃ M, Band Y n M := by
  obtain ⟨L,hL⟩ := hY.compact.exists_bound_of_continuousOn
    (((continuous_field d).comp (continuous_base d)).continuousOn)
  obtain ⟨K,hK⟩ := hY.compact.exists_bound_of_continuousOn
    (((centre_cont d).comp (continuous_base d)).continuousOn)
  let M := max 1 (max L K)
  have hm (t : ℝ) : |centre (base (Y t))| ≤ M := by
    simpa only [Function.comp_apply,Real.norm_eq_abs] using
      (hK _ (mem_range_self t)).trans (show K ≤ M from (le_max_right L K).trans (le_max_right 1 _))
  refine ⟨M,le_max_left _ _,fun t => ?_,hm,fun t => ?_⟩
  · simpa only [electric,Function.comp_apply,Real.norm_eq_abs] using
      (hL _ (mem_range_self t)).trans (show L ≤ M from
        (le_max_left _ K).trans (le_max_right 1 _))
  have he := hn.centre_pressure t
  rw [hn.pressure_eq t (levels_open zero_level),hn.quantile_zero,add_zero,
    ← centre_shift hn] at he
  have hh := (le_abs_self _).trans (hm t)
  linarith only [he,mul_le_mul_of_nonneg_right hh (hn.pos t d).le]

namespace Band
variable (h : Band Y n M)
include h

theorem pos : 0 < M := zero_lt_one.trans_le h.large

theorem contrast_lower (hn : FullProfile ε Y n) {δ : ℝ} (hd : 0 < δ)
    (hr : M/δ ≤ r) (t : ℝ) : 1 - δ ≤ contrast d n t r := by
  have hp := (div_pos h.pos hd).trans_le hr
  have hh := (hn.symm t r)
  have he := (tail_mass hn t hp).trans ((le_abs_self _).trans (h.mass t))
  have hi := (div_le_iff₀ hd).mp hr
  unfold contrast
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,hi,mul_nonneg hp.le (hn.interior t (d-r)).1.le,
    congrArg (fun z => r*z) hh]

end Band
end Pulse
end PeriodicFronts
