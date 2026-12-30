module
public import Solutions.FirstPeriod
public import Solutions.CommonOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The observed speed integral and all regular periodic solutions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Φ Ψ : ℝ → X d} {w : ℝ → ℝ} {f : Shape} {b δ : ℝ}

theorem outer_speed_exists : ∃ w : ℝ → ℝ, Speed w := by
  obtain ⟨m,p,h,_⟩ := branch_goal
  exact ⟨speedSum m p,⟨m,p,h,rfl⟩,h.continuous_speed,fun _ hs => h.positive_speed hs,
    h.speed_deriv⟩

theorem PhaseClose.shift (hp : PhaseClose Φ f b δ) (h : SameOrbit Φ Ψ) :
    PhaseClose Ψ f b δ := by
  obtain ⟨s,hs⟩ := h
  intro t
  rw [hs]
  exact hp _

/-- The speed and the shape have already been fixed. The rectangle can
depend on the compact level range and the tolerance, never on a phase. -/
theorem Plan.Anchor.close_all (hf : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
    (hu : Small fun ε η => ∀ Φ Ψ : ℝ → X d,
      Orbit ε η Φ → Orbit ε η Ψ → SameOrbit Φ Ψ)
    (hb : b ∈ levels) (hd : 0 < δ) :
    Small fun ε η => ∀ Ψ : ℝ → X d, Orbit ε η Ψ →
      PhaseClose Ψ f b δ ∧ ∀ T, LeastPeriod Ψ T → |T-f.travel w| < δ := by
  obtain ⟨W,hW⟩ := existence_goal d hs
  apply small_iff.mpr
  filter_upwards [hW.ev,hu.ev,(first_period_goal d hs w hw f hf W δ hd b hb).ev]
    with z hz hh he
  obtain ⟨Φ,P,hp⟩ := hz
  intro Ψ hΨ
  have hs' := hh Φ Ψ hp.1 hΨ
  have hr := he Φ P hp
  refine ⟨PhaseClose.shift hr.2 hs',fun T hT => ?_⟩
  rw [hT.unique (hs'.least hp.2.2.1)]
  exact hr.1

theorem period_limit_of_class (hs : floorS d < sLow)
    (hu : Small fun ε η => ∀ Φ Ψ : ℝ → X d,
      Orbit ε η Φ → Orbit ε η Ψ → SameOrbit Φ Ψ) : PeriodLimit d := by
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨f,hf⟩ := anchor_goal d hs w hw
  have he := fun {b δ : ℝ} (hb : b ∈ levels) (hd : 0 < δ) => hf.close_all hs hw hu hb hd
  refine ⟨f.travel w,hf.2.1,?_,fun δ hd => ?_⟩
  · obtain ⟨m,p,ho,hmp⟩ := hw.1
    refine ⟨m,p,f.u,f.r,f.z,ho,(hf.1.1 0).1,by rw [← hmp]; exact hf.2.2,?_⟩
    intro b hb δ hd
    refine (he hb hd).imp ?_
    intro ε η _ _ hh Φ hp t
    obtain ⟨Q,hQ,hc⟩ := (hh Φ hp).1 t
    refine ⟨Q,hQ,fun y hy => ?_⟩
    simpa only [Shape.M,abs_of_nonneg hy.1] using hc y hy
  exact (he (show (0:ℝ) ∈ levels from ⟨le_rfl,zero_lt_one⟩) hd).imp
    fun _ _ _ _ hh Φ hp => (hh Φ hp).2

end PeriodicFronts
