module
public import Solutions.RecurEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure center and fixed readout bounds through a limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℕ → ℝ → Shape}

namespace Converges
variable (h : Converges d k M P G) (hw : Speed w)
include h


include hw

theorem amount_limit (t : ℝ) (hδ : 0 < δ) (hp : 0 < p) :
    Tendsto (fun i => amount (P i t) w δ p) atTop (𝓝 (amount (G t) w δ p)) := by
  have hx : Tendsto (fun i => cross (P i t) w δ p) atTop (𝓝 (cross (G t) w δ p)) :=
    (h.length_limit hw t hp hδ tendsto_const_nhds).const_sub 1
  have hz := level_max (cross_mem (h.read t).valid hw hδ hp)
  obtain ⟨b,hb,hb'⟩ := exists_between hz.2
  have hb₀ : b ∈ levels := ⟨hz.1.trans hb.le,hb'⟩
  have hi : Icc 0 b ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hb'⟩
  have hm := (tendsto_const_nhds (x := (0:ℝ))).max hx
  refine (Recur.primitive (F := fun i x => velocity (P i t) w x p)
    (C := 1/(p*B b)) (fun i => (vel_cont (h.reads i t).valid hw hp).mono hi)
    (fun i x he => ?_) (fun _ he => h.velocity_limit hw t (levels_open (hi he)) hp)
    hm ⟨hz.1,hb.le⟩ ((hm.eventually_lt_const hb).mono fun i he =>
      ⟨le_max_left _ _,he.le⟩)).add (tendsto_const_nhds.min hx)
  rw [abs_of_pos (velocity_pos (h.reads i t).valid hw (levels_open (hi he)) hp)]
  exact (vel_bounds (h.reads i t).valid hw (levels_open (hi he)) hp).2.trans
    (one_div_le_one_div_of_le (mul_pos hp (B_pos (levels_open hb₀)))
      (mul_le_mul_of_nonneg_left (B_anti (hi he) hb₀ he.2) hp.le))

theorem center_limit (hn : Near d) (t : ℝ) :
    Tendsto (fun i => center d (P i t) w) atTop (𝓝 (center d (G t) w)) :=
  anti isOpen_Ioi (amount_anti (h.read t).valid hw hn.1)
    (center_spec hn (h.read t).valid hw).1 (center_spec hn (h.read t).valid hw).2
    tendsto_const_nhds (fun _ hp => h.amount_limit hw t hn.1 hp)
    (fun i => ⟨amount_anti (h.reads i t).valid hw hn.1,
      center_spec hn (h.reads i t).valid hw⟩)

omit h in
theorem bracket_read (hf : Readout d k M f) :
    ∀ y ∈ levels, press f w y ∈ Icc (width*(1/M)) (width*(1/k)) := by
  refine fun _ hy => press_bracket hf.valid hw (fun s hs x hx => ?_) hy
  have hr := hf.read _ hs
  have hu := hr.slope x hx
  exact ⟨one_div_le_one_div_of_le (hr.pos.trans_le hu.1) hu.2,
    one_div_le_one_div_of_le hr.pos hu.1⟩

theorem bounds (t : ℝ) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∀ y ∈ levels, press (G t) w y ∈ Icc a b) ∧
    (∀ i y, y ∈ levels → press (P i t) w y ∈ Icc a b) :=
  ⟨_,_,mul_pos width_pos (one_div_pos.mpr (((h.read t).read _ low_band).M_pos)),
    mul_pos width_pos (one_div_pos.mpr (((h.read t).read _ low_band).pos)),
    bracket_read hw (h.read t),fun i => bracket_read hw (h.reads i t)⟩

end Converges

end Recur

end PeriodicFronts
