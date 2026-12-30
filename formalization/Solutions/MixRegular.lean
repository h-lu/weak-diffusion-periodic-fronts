module
public import Solutions.MixContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Regular times, the Neumann condition and the actual time derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem diff (hg : ContDiffOn ℝ ∞ g openLevels) (hx : x ∈ openLevels) :
    HasDerivAt g (deriv g x) x :=
  ((hg.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem diff_smooth (hg : ContDiffOn ℝ ∞ g openLevels) :
    ContDiffOn ℝ ∞ (deriv g) openLevels := hg.deriv_of_isOpen isOpen_Ioo (by simp)

theorem twice (hg : ContDiffOn ℝ ∞ g openLevels) (hx : x ∈ openLevels) :
    HasDerivAt (deriv g) (deriv (deriv g) x) x :=
  diff (diff_smooth hg) hx

theorem even_deriv (hg : ContDiffOn ℝ ∞ g openLevels) (he : ∀ x ∈ levels, g (-x) = g x) :
    deriv g 0 = 0 := by
  have hv := diff hg (levels_open zero_level)
  have hd : HasDerivAt g (deriv g 0 * -1) 0 := by
    have hv' : HasDerivAt g (deriv g 0) (-(0:ℝ)) := by simpa using hv
    refine (hv'.comp 0 (hasDerivAt_id' (0:ℝ)).fun_neg).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open zero_level)] with x hx
    exact (even_open he hx).symm
  linarith only [hv.unique hd]

theorem B_smooth : ContDiffOn ℝ ∞ B openLevels :=
  contDiffOn_const.sub (contDiffOn_id.pow 2)

namespace Flow
variable (F : Flow α k K l r)

def rate (t x : ℝ) := fderiv ℝ (Function.uncurry F.g) (t,x) (1,0)
def V (t : ℝ) := flux (F.a t) (F.g t)

theorem space {H : ST} (hm : H ∈ ({F.a,F.g,F.j} : Set ST)) (ht : t ∈ F.regular) :
    ContDiffOn ℝ ∞ (H t) openLevels :=
  (F.smooth H hm).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)

theorem flux_smooth (ht : t ∈ F.regular) : ContDiffOn ℝ ∞ (F.V t) openLevels :=
  (((B_smooth.pow 2).mul (F.space (H := F.a) (by simp) ht))).mul
    (F.space (H := F.g) (by simp) ht)

theorem flux_even (ht : t ∈ Icc l r) (hx : x ∈ levels) : F.V t (-x) = F.V t x := by
  obtain ⟨he,hf,_⟩ := (F.data _ ht).2.2.2.2.2.2.1 _ hx
  simp only [V,flux,B,neg_sq,he,hf]

theorem flux_neumann (ht : t ∈ F.regular) : deriv (F.V t) 0 = 0 :=
  even_deriv (F.flux_smooth ht) (fun _ => F.flux_even (F.incl ht))

theorem rate_cont :
    ContinuousOn (Function.uncurry F.rate) (F.regular ×ˢ openLevels) :=
  ((F.smooth F.g (by simp)).continuousOn_fderiv_of_isOpen
    (F.open_regular.prod isOpen_Ioo) (by simp)).clm_apply continuousOn_const

theorem g_time (ht : t ∈ F.regular) (hx : x ∈ openLevels) :
    HasDerivAt (fun s => F.g s x) (F.rate t x) t :=
  deriv_time_component (f := Function.uncurry F.g)
    (((F.smooth F.g (by simp)).contDiffAt
      ((F.open_regular.prod isOpen_Ioo).mem_nhds (show (t,x) ∈ F.regular ×ˢ openLevels from ⟨ht,hx⟩))).differentiableAt (by simp))

theorem rate_eq (ht : t ∈ F.regular) (hx : x ∈ levels) :
    F.rate t x = deriv (deriv (F.V t)) x + 2*F.V t 0 + F.j t x :=
  (F.g_time ht (levels_open hx)).unique (F.equation t ht x hx)

end Flow

end Mix

end PeriodicFronts
