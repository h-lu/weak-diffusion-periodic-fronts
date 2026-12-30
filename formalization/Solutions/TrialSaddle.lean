module
public import Solutions.TrialGraphParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two comparisons that squeeze the entropy increment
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

def saddle (d : ℝ) (G : ℝ → Shape) (w : ℝ → ℝ) (t : ℝ) (e : ℝ × ℝ) :=
  payoff d (path G t) w e.1 (press (path G e.2) w)

def centerAt (d : ℝ) (G : ℝ → Shape) (w : ℝ → ℝ) (t : ℝ) :=
  center d (path G t) w

variable (Γ : Frame d a b C w G)
include Γ

theorem saddle_upper (t r : ℝ) :
    saddle d G w t (centerAt d G w t,r) ≤ (along d G w t).H :=
  setIntegral_mono_on (row_int Γ (Γ.graph r) (Γ.center_mem t) t)
    (energy_int Γ.near (Γ.valid t) Γ.speed) measurableSet_Ico
    (fun _ hy => energy_max Γ.near (Γ.valid t) Γ.speed hy ((Γ.graph r).positive hy))

theorem edge_min (t : ℝ) (hc : c ∈ Icc a b) (hp : 0 < p) :
    edgeValue d (path G t) w (centerAt d G w t) p ≤ edgeValue d (path G t) w c p := by
  have hq := (Γ.graph t).lower.trans_le hc.1
  have hr := center_pos Γ.near (Γ.valid t) Γ.speed
  have hd := opt_one_cont Γ.near (Γ.valid t) Γ.speed
  exact (le_add_of_nonneg_left (endpoint_min Γ.near (Γ.valid t) Γ.speed hq)).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals
      ((hd.mono (pos_interval hq hr)).intervalIntegrable)
      ((hd.mono (pos_interval hr hp)).intervalIntegrable))

theorem saddle_lower (t : ℝ) (hc : c ∈ Icc a b) :
    (along d G w t).H ≤ saddle d G w t (c,t) := by
  change payoff d (path G t) w (center d (path G t) w) (press (path G t) w) ≤
    payoff d (path G t) w c (press (path G t) w)
  rw [graph_parts Γ (Γ.graph t) (Γ.center_mem t) t,graph_parts Γ (Γ.graph t) hc t]
  exact add_le_add (edge_min Γ t hc ((Γ.graph t).positive zero_level)) le_rfl

theorem saddle_increment (t u : ℝ) :
    (along d G w u).H - (along d G w t).H ∈
      Icc (saddle d G w u (centerAt d G w u,t) - saddle d G w t (centerAt d G w u,t))
        (saddle d G w u (centerAt d G w t,u) - saddle d G w t (centerAt d G w t,u)) :=
  ⟨sub_le_sub (saddle_upper Γ u t) (saddle_lower Γ t (Γ.center_mem u)),
    sub_le_sub (saddle_lower Γ u (Γ.center_mem t)) (saddle_upper Γ t u)⟩

end TrialFlow

end PeriodicFronts
