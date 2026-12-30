module
public import Solutions.PulseMass
public import Solutions.CenteredMass
public import Solutions.SmoothStrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of the nonlinear source in the mass on a symmetric interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {Q : ℝ → D d} {r : ℝ}

/-- Four times the true mass to the left of the centre. -/
def centre (q : D d) := observe q + 4 * anchored (density q) d

theorem centre_cont (d : ℝ) : Continuous (centre (d := d)) :=
  (continuous_observe d).add (continuous_const.mul ((anchor_cont d).comp
    (continuous_id'.prodMk continuous_const)))

def contrast (d : ℝ) (n : ST) (t r : ℝ) := n t (d+r) - n t (d-r)
def gradient (d : ℝ) (n : ST) (t r : ℝ) := 1 - (n t (d+r) + n t (d-r))
def curvature (d : ℝ) (n : ST) (t r : ℝ) := spatialD n t (d-r) - spatialD n t (d+r)
def transport (Q : ℝ → D d) (n : ST) (t r : ℝ) := -coeff Q t * contrast d n t r

theorem centre_rate (hn : HasProfile ε Q n) (hr : SpatialRegular n) (ht : 0 < t) :
    HasDerivAt (fun s => centre (Q s))
      (4*coeff Q t*(n t d*(1-n t d)) + 4*ε*spatialD n t d) t := by
  have he := ((hn.primitive_time (half_pos ht) (half_lt_self ht) d).const_mul 4).add_const
    (observe (Q (t/2)))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [boundaryFlux,flux]
    ring
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with u hu
  have hf := hn.observation hr (half_pos ht) (le_of_lt hu)
  have hv : anchored (density (Q u)) d = anchored (n u) d :=
    intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae (hn.version _ ((half_pos ht).trans hu)).symm)
  dsimp only [centre,primitive]
  rw [hv]
  linarith only [hf]

theorem missing_contact (hn : HasProfile ε Q n) (ht : 0 < t) (r : ℝ) :
    ContactDerivatives (fun s => missing (Q s)) t r
      (ε * curvature d n t r + transport Q n t r * gradient d n t r)
      (gradient d n t) (curvature d n t r) := by
  refine ⟨?_,Eventually.of_forall fun x =>
    missing_rate (hn.profile.space ht) (hn.version _ ht) x,?_⟩
  · have he := ((hn.primitive_time (half_pos ht) (half_lt_self ht) (d+r)).fun_sub
      (hn.primitive_time (half_pos ht) (half_lt_self ht) (d-r))).const_sub r
    refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
    · unfold boundaryFlux flux transport curvature gradient contrast
      ring
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [missing_eq (hn.version _ hu),primitive,primitive,add_sub_add_right_eq_sub]
  have hr := (hn.dx _ ht (d+r)).comp r ((hasDerivAt_id' r).const_add d)
  have hl := (hn.dx _ ht (d-r)).comp r ((hasDerivAt_id' r).const_sub d)
  exact ((hr.fun_add hl).const_sub 1).congr_deriv (by unfold curvature; ring)

theorem transport_abs (hn : HasProfile ε Q n) (ht : 0 < t) (r : ℝ) :
    |transport Q n t r| ≤ |coeff Q t| := by
  rw [transport,abs_mul,abs_neg]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [contrast,abs_le]
  obtain ⟨ha,hb⟩ := hn.range _ ht (d+r)
  obtain ⟨hc,hd⟩ := hn.range _ ht (d-r)
  constructor <;> linarith

theorem missing_path (hn : HasProfile ε Q n) :
    ContinuousOn (Function.uncurry (fun s => missing (Q s))) (Ici (0:ℝ) ×ˢ (univ : Set ℝ)) :=
  (missing_cont d).comp_continuousOn
    ((hn.path.comp (continuousOn_fst (s := Ici (0:ℝ) ×ˢ (univ : Set ℝ)))
      (fun _ h => h.1)).prodMk continuousOn_snd)

end Pulse
end PeriodicFronts
