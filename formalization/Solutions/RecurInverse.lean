module
public import Solutions.RecurMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity of the entire trial mass curve and its positive inverse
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

theorem mean_limit (t : ℝ) (hb : 0 ≤ b) (hv : 0 < v) :
    Tendsto (fun i => mean (P i t) w b v) atTop (𝓝 (mean (G t) w b v)) := by
  refine (h.weighted hw t (F := fun i => recip (P i t) b v) (H := recip (G t) b v)
    (C := 1/v) (fun i => recip_cont (h.reads i t).valid hb hv) ?_ ?_).div
      (h.duration hw t) ((h.read t).valid.travel_pos hw).ne'
  · intro i s hs
    have hf := (h.reads i t).valid
    rw [abs_of_pos (recip_pos hf hb hv hs)]
    exact one_div_le_one_div_of_le hv (le_add_of_nonneg_right (mul_nonneg hb (disp_nonneg hf hs)))
  intro s hs
  have hd : Tendsto (fun i => disp (P i t) s) atTop (𝓝 (disp (G t) s)) :=
    ((h.at_shift t hs).sub (h.at_shift t low_band)).div_const _
  exact tendsto_const_nhds.div ((hd.const_mul b).const_add v)
    (denom_pos (h.read t).valid hb hv hs).ne'

theorem inverse_limit (t : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (hp : 0 < p) :
    Tendsto (fun i => inverse (P i t) w b p) atTop (𝓝 (inverse (G t) w b p)) :=
  anti isOpen_Ioi (mean_anti (h.read t).valid hw hb.1)
    (solve (h.read t).valid hw hb hp).1 (solve (h.read t).valid hw hb hp).2
    tendsto_const_nhds (fun _ hx => h.mean_limit hw t hb.1 hx)
    (fun i => ⟨mean_anti (h.reads i t).valid hw hb.1,solve (h.reads i t).valid hw hb hp⟩)

theorem velocity_limit (t : ℝ) (hx : x ∈ openLevels) (hp : 0 < p) :
    Tendsto (fun i => velocity (P i t) w x p) atTop (𝓝 (velocity (G t) w x p)) :=
  (h.inverse_limit hw t (B_mem hx) hp).div_const _

theorem mass_limit (t : ℝ) (hl : l ∈ strip) (hp : 0 < p) :
    Tendsto (fun i => mass (P i t) w p l) atTop (𝓝 (mass (G t) w p l)) := by
  simp only [mass,intervalIntegral.integral_of_le hl.1,← integral_Icc_eq_integral_Ioc]
  refine average (C := 2 * (1/p) / (2-l)) measurableSet_Icc measure_Icc_lt_top.ne
    (fun i => (shell_cont (h.reads i t).valid hw hp).mono (within_strip hl)) ?_
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      ((h.inverse_limit hw t (B_closed (strip_reflect (within_strip hl hx))) hp).const_mul 2).div_const _)
  intro i x hx
  have hf := (h.reads i t).valid
  rw [abs_of_pos (shell_pos hf hw hp (within_strip hl hx))]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (inv_bounds hf hw
      (B_closed (strip_reflect (within_strip hl hx))) hp).2 two_pos.le)
    (sub_pos.mpr hl.2) (sub_le_sub_left hx.2 _)

theorem length_limit (t : ℝ) (hp : 0 < p) (hq : 0 < q)
    {R : ℕ → ℝ} (hr : Tendsto R atTop (𝓝 q)) :
    Tendsto (fun i => lengthAt (P i t) w p (R i)) atTop (𝓝 (lengthAt (G t) w p q)) := by
  have he := solve_mass (h.read t).valid hw hp hq
  refine Recur.root (F := fun i => mass (P i t) w p) isOpen_Ioo
    ((mass_inc (h.read t).valid hw hp).mono Ioo_subset_Ico_self)
    he.1 he.2 hr (fun _ hx => h.mass_limit hw t (Ioo_subset_Ico_self hx) hp) ?_
  filter_upwards [hr.eventually_const_lt hq] with i hi
  exact ⟨(mass_inc (h.reads i t).valid hw hp).mono Ioo_subset_Ico_self,
    solve_mass (h.reads i t).valid hw hp hi⟩

end Converges

end Recur

end PeriodicFronts
