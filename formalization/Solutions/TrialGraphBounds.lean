module
public import Solutions.TrialRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common pressure interval and weighted gradient bound for every graph on a limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure PressureGraph (a b C : ℝ) (P : ℝ → ℝ) : Prop where
  lower : 0 < a
  upper : 0 < b
  pos : 0 < C
  range : ∀ y ∈ levels, P y ∈ Icc a b
  rate : ∀ y ∈ levels, HasDerivAt P (deriv P y) y
  smooth : ContinuousOn (deriv P) levels
  bound : ∀ y ∈ levels, |deriv P y| * (1-y) ≤ C

namespace PressureGraph
variable {P : ℝ → ℝ} (h : PressureGraph a b C P)
include h

theorem cont : ContinuousOn P levels :=
  fun _ hy => (h.rate _ hy).continuousAt.continuousWithinAt

theorem positive (hy : y ∈ levels) : 0 < P y := h.lower.trans_le (h.range _ hy).1

theorem ordered : a ≤ b := (h.range _ zero_level).1.trans (h.range _ zero_level).2

end PressureGraph

structure Frame (d a b C : ℝ) (w : ℝ → ℝ) (G : ℝ → Shape) : Prop where
  near : Near d
  speed : Speed w
  valid : ∀ t, (path G t).Valid d
  graph : ∀ t, PressureGraph a b C (press (path G t) w)

theorem Frame.center_mem (g : Frame d a b C w G) (t : ℝ) :
    center d (path G t) w ∈ Icc a b :=
  (center_in g.near (g.valid t) g.speed (g.graph t).lower (g.graph t).upper (g.graph t).range).1

theorem frame_exists (hn : Near d) (h : SampleLimit A W k M G) (hw : Speed w) :
    ∃ a b C : ℝ, Frame d a b C w G := by
  obtain ⟨a,b,ha,hb,hp⟩ := uniform_press hn h.occurs hw
  obtain ⟨C,hC,hg⟩ := slope_uniform h hn.low
  have hk := ((h.readout 0).read _ low_band).pos
  have hW := width_pos
  refine ⟨a,b,width * (2*(1/k)+(1/k)^2*C),hn,hw,fun _ => h.valid _,fun t =>
    ⟨ha,hb,by positivity,hp _,fun _ hy => press_deriv (h.valid _) (h.readout _).regular hw hy,
      path_grad h hw (R := fun _ => t) continuousOn_const continuousOn_id (fun _ hy => hy),?_⟩⟩
  intro y hy
  have he := scaled_grad (h.valid (rescaled t)) (h.readout _) hw hy (hg _ _ hy)
  rw [abs_mul,abs_of_pos (B_pos (levels_open hy)),mul_comm] at he
  exact (mul_le_mul_of_nonneg_left (Green.B_lower hy) (abs_nonneg _)).trans he

end TrialFlow

end PeriodicFronts
