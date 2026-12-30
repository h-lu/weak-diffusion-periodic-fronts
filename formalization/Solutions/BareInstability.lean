module
public import Solutions.BroadData
public import Solutions.FieldResponse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual Lyapunov instability in the bare H² and field metric

At a field minimum, the feedback is zero on the orbit. Wide perturbations
of unchanged signed mass have a strictly negative initial feedback with
a common bound on their physical norms. Hence there is a common exit time
and a gap below every phase, for arbitrarily small bare distances.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a θ : ℝ} {U : Evolution d} {Φ : ℝ → X d}

theorem RegularPeriodic.feedback_min (h : RegularPeriodic ε η Φ) (hη : 0 < η)
    (hm : ∀ s : ℝ, electric Φ θ ≤ electric Φ s) :
    feedback (base (Φ θ)) = 0 := by
  have hj : IsLocalMin (electric Φ) θ := Eventually.of_forall hm
  have hz := hj.hasDerivAt_eq_zero (h.1.2.2.1 θ (mem_univ _))
  exact (div_eq_zero_iff.mp hz).resolve_right hη.ne'

theorem broaden_response (hε : 0 < ε) (hη : 0 < η) (hU : WellPosed ε η U)
    (x : X d) (hx : feedback (base x) = 0) (ha : 0 < a) :
    ∃ t b : ℝ, 0 < t ∧ 0 < b ∧ ∀ᶠ L in atTop,
      Broad (broaden x a L) x a L ∧
      electric (U (base (broaden x a L))) t ≤ field (base x) - b := by
  let m := 4*a * ∫ z in Iio (0 : ℝ), ref z
  have hm : 0 < m := by
    have := log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold m
    rw [ref_half_mass]
    positivity
  let K := ‖(base x).val‖ + m
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨t,b,ht,hb,he⟩ := uniform_field_drop (d := d) hε hη hK
    (show 0 < beta * (m/2) by unfold beta; positivity)
  have hobs : Tendsto (fun L => observe (base (broaden x a L))) atTop
      (𝓝 (observe (base x)+m)) := broaden_observe x ha
  refine ⟨t,b,ht,hb,?_⟩
  filter_upwards [eventually_ge_atTop a,hobs.eventually
    (Icc_mem_nhds (show observe (base x) + m/2 < observe (base x) + m by linarith)
      (show observe (base x)+m < observe (base x) + 2*m by linarith))] with L hL ho
  have hj := (broaden_spec x ha hL).1
  have hn : ‖(base (broaden x a L)).val‖ ≤ K := by
    unfold K
    rw [ambient_norm, norm_excess, ambient_norm, norm_excess]
    change _ + |field (base (broaden x a L))| ≤ _
    rw [hj.1,field]
    linarith only [ho.2]
  have hf : feedback (base (broaden x a L)) ≤ -(beta * (m/2)) := by
    rw [feedback,hj.1]
    rw [feedback] at hx
    unfold beta at hx ⊢
    linarith only [hx,ho.1]
  refine ⟨hj,?_⟩
  rw [electric,wellPosed_unique hU hε hη _ ht, evolveX_base hε hη _ ht]
  exact (he _ hn hf).trans (by rw [hj.1])

theorem broadening_goal : Plan.BroadeningGoal := by
  intro d _ W
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro ε η he U hU Φ T hΦ
  obtain ⟨θ,hθ⟩ := hΦ.1.1.min_field
  obtain ⟨t,b,ht,hb,hh⟩ := broaden_response he.1 he.2.2.1 hU.1.1 (Φ θ)
    (hΦ.1.1.feedback_min he.2.2.1 hθ) one_pos
  exact ⟨θ,1,t,b,hθ,one_pos,ht,hb,broaden (Φ θ) 1,
    broaden_hDist _ one_pos,broaden_observe _ one_pos,hh⟩

/-- The exit radius works uniformly for all initial radii and the exit
time can also be chosen independently of the initial radius. -/
theorem fixed_exit (hε : 0 < ε) (hη : 0 < η) (hU : WellPosed ε η U)
    (hΦ : RegularPeriodic ε η Φ) :
    ∃ b t : ℝ, 0 < b ∧ 0 < t ∧ ∀ δ : ℝ, 0 < δ →
      ∃ x : X d, distH x Φ < δ ∧ b ≤ distH (U (base x) t) Φ := by
  obtain ⟨θ,hθ⟩ := hΦ.min_field
  obtain ⟨t,b,ht,hb,he⟩ := broaden_response hε hη hU (Φ θ)
    (hΦ.feedback_min hη hθ) one_pos
  refine ⟨b,t,hb,ht,fun δ hδ => ?_⟩
  obtain ⟨L,⟨_,hL⟩,hs⟩ := (he.and ((broaden_hDist (Φ θ) one_pos).eventually_lt_const hδ)).exists
  refine ⟨_,(distH_le _ Φ θ).trans_lt hs,le_ciInf fun s => ?_⟩
  let y := U (base (broaden (Φ θ) 1 L)) t
  have hv : b ≤ electric Φ s - field (base y) := by
    change field (base y) ≤ electric Φ θ - b at hL
    linarith [hθ s]
  exact (hv.trans (neg_sub (field (base y)) (electric Φ s) ▸
    neg_le_abs (field (base y) - electric Φ s))).trans (le_add_of_nonneg_left dist_nonneg)

theorem unstable_bare (hε : 0 < ε) (hη : 0 < η) (hU : WellPosed ε η U)
    (hΦ : RegularPeriodic ε η Φ) : UnstableH U Φ := by
  obtain ⟨b,t,hb,ht,he⟩ := fixed_exit hε hη hU hΦ
  refine ⟨b,hb,fun δ hδ => ?_⟩
  obtain ⟨x,hx,hh⟩ := he δ hδ
  exact ⟨x,hx,t,ht,hh⟩

theorem unstable_physical (hε : 0 < ε) (hη : 0 < η)
    (hΦ : RegularPeriodic ε η Φ) : UnstableH (evolveX hε hη) Φ :=
  unstable_bare hε hη (wellPosed d hε hη) hΦ

end PeriodicFronts
