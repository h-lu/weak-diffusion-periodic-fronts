module
public import Solutions.BackwardDissipation
public import Solutions.StationaryUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From vanishing dissipation to identification of the entire limiting trajectory
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : ℝ → Trial} {G : ℝ → Shape} {w : ℝ → ℝ} {f : Shape}

theorem Plan.Averaged.time_constant (ha : Averaged w G)
    (hm : ∀ s y, y ∈ levels → (G s).mean w y = (G s).mean w 0) (s t : ℝ) :
    EqOn (G s).M (G t).M levels := by
  intro y hy
  have hz (u : ℝ) : HasDerivAt (fun r => (G r).M y) 0 u := by
    have hd := ((ha u).2.2 y hy).2
    rwa [hm u y hy,sub_self,mul_zero] at hd
  exact is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) s t

/-- Occurrence for the constant member uses the *original* sample and all
orders of its spatial convergence, including the endpoint at the centre. -/
theorem Plan.Occurs.constant_at (ho : Occurs d G) (ha : Averaged w G)
    (hm : ∀ s y, y ∈ levels → (G s).mean w y = (G s).mean w 0) (s : ℝ) :
    Occurs d (fun _ => G s) := by
  obtain ⟨W,P,hP,htr⟩ := ho.2
  exact ⟨fun _ => ho.1 s,W,P,hP,htr.congr (fun t => ha.time_constant hm t s)⟩

/-- Only the entropy construction and response estimates enter the nonlinear
calculation. The past linear equation is treated separately. -/
theorem near_nonlinear (he : EntropyGoal) (hm : MassFormGoal)
    (hn : Near d) (hw : Speed w) (hf : Anchor d w f) (ho : Occurs d G) (s : ℝ) :
    SameShape (G s) f := by
  have ha := ho.averaged hn.low hw
  obtain ⟨A,hA,hE⟩ := he d hn w hw G ho ha
  have hC := hm d hn w hw G ho ha A hA
  have hc := ho.constant_at ha (fun t _ hy => hA.constant_mean hE hC t hy) s
  exact (hc.anchor hn.low hw).unique hn.low hw hf

theorem near_rigidity_of_dissipation (he : EntropyGoal) (hm : MassFormGoal)
    (hl : NearComparisonGoal) : NearRigidityGoal := by
  intro d hn w hw f hf
  exact ⟨fun _ ho => near_nonlinear he hm hn hw hf ho,(hl d hn w hw f hf).2⟩

theorem rigid_limit_of_regions (hn : NearRigidityGoal) (hl : FarComparisonGoal)
    (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f) : RigidLimit d w f := by
  rcases le_total (gap d) (5/3) with h | h
  · exact hn d ⟨div_pos (sub_pos.mpr hs) width_pos,h⟩ w hw f hf
  exact hl d hs h w hw f hf

end PeriodicFronts
