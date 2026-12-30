module
public import Solutions.MeshDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact potential increments and the slopes across consecutive visits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ : ℝ} {w : ℝ → ℝ}
  {a b c : ℕ → ℝ}

namespace Plan.Sample.Legal
variable (h : A.Legal W)
include h

theorem measured_eq (i : ℕ) (t : ℝ) (hy : y ∈ levels) :
    A.measuredP y i t = pressureRatio (A.Y i t) y := by
  obtain ⟨_,hn⟩ := h.profile i
  have hv := levels_open hy
  rw [measuredP,inverseSlope,(h.2 i).2.derivative hn t hv,pressureRatio,stateP_eq _ hv]

theorem potential_at (i : ℕ) (t : ℝ) (hy : y ∈ levels) :
    A.M i (A.diffusionTime i t) y = PeriodicFronts.potential (A.Q i t) y := by
  change PeriodicFronts.potential (A.Q i (A.physicalTime i (A.diffusionTime i t))) |y| = _
  rw [h.physical_diffusion,abs_of_nonneg hy.1]

theorem potential_secant (i : ℕ) (a b : ℝ) (hy : y ∈ levels) :
    _root_.slope (fun s => A.M i s y) (A.diffusionTime i a) (A.diffusionTime i b) =
      2*((∫ t in a..b, A.measuredP y i t)-(∫ t in a..b, A.measuredP 0 i t))/(b-a) := by
  have he := h.1.1 i
  obtain ⟨_,hn⟩ := h.profile i
  have hd (t : ℝ) : HasDerivAt (fun s => PeriodicFronts.potential (A.Q i s) y)
      (2*A.ε i*(A.measuredP y i t-A.measuredP 0 i t)) t := by
    rw [h.measured_eq _ _ hy,h.measured_eq _ _ zero_level]
    exact (h.2 i).2.potential_time hn (h.2 i).1.2.1.1 he.1 he.2 _ hy
  have h₁ := (h.measured_cont i hy).intervalIntegrable (μ := volume) a b
  have h₂ := (h.measured_cont i zero_level).intervalIntegrable (μ := volume) a b
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((h₁.sub h₂).const_mul (2*A.ε i))
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h₁ h₂]
    at hi
  rw [slope_def_field,h.potential_at i b hy,h.potential_at i a hy,← hi,
    diffusionTime,diffusionTime,← mul_sub,sub_sub_sub_cancel_right,
    mul_comm 2 (A.ε i),mul_assoc,mul_div_mul_left _ _ he.1.ne']

theorem visits : ∃ a b : ℕ → ℤ → ℝ,
    (∀ i j, Turn W (A.ε i) (A.η i) (A.Y i) (a i j) (b i j) (a i (j+1))) ∧
    TimeMesh (fun i j => A.diffusionTime i (a i j)) (fun i => A.ε i*(2*W.long)) := by
  choose a b ht using fun i => (h.2 i).1.2.2.1
  refine ⟨a,b,ht,?_,fun i => ⟨A.ε i*W.short,mul_pos (h.1.1 i).1 W.pos,fun j => ?_⟩⟩
  · simpa only [zero_mul] using h.1.2.1.mul_const (2*W.long)
  rw [diffusionTime,diffusionTime,← mul_sub,sub_sub_sub_cancel_right]
  have ha := (ht i j).1
  have hb := (ht i j).2.1
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [W.pos,ha.1,hb.1]) (h.1.1 i).1.le,
    mul_le_mul_of_nonneg_left (by linarith [ha.2,hb.2]) (h.1.1 i).1.le⟩

end Plan.Sample.Legal


theorem SampleTurn.secant (ht : SampleTurn A W τ a b c) (h : SampleLimit A W k M G)
    (hs : floorS d < sLow) (hw : Speed w) (hy : y ∈ levels) :
    Tendsto (fun i => _root_.slope (fun s => A.M i s y)
      (A.diffusionTime i (a i)) (A.diffusionTime i (c i))) atTop
      (𝓝 (2*((G τ).mean w y-(G τ).mean w 0))) := by
  have hp := (h.valid τ).travel_pos hw
  have hl := (((ht.pressure h hs hw hy).sub (ht.pressure h hs hw zero_level)).const_mul 2).div
    (ht.duration h hs hw) hp.ne'
  rw [← mul_sub,mul_left_comm,mul_div_cancel_left₀ _ hp.ne'] at hl
  exact hl.congr fun i => (h.legal.potential_secant _ _ _ hy).symm

theorem SampleLimit.smooth_potential (h : SampleLimit A W k M G) :
    SmoothLimit openLevels A.M (fun τ => (G τ).M) :=
  h.smooth.potential.congr isOpen_Ioo (fun i t _ hy => h.legal.potential i t hy)
    (fun τ _ hy => (h.readout τ).profile hy)

theorem SampleLimit.values (h : SampleLimit A W k M G) (hy : y ∈ levels) :
    ContinuousLimit univ (fun i t => A.M i t y) (fun t => (G t).M y) :=
  h.smooth_potential.values.compose (f := fun t : ℝ => (t,y))
    (fun _ _ => continuousAt_id.prodMk_nhds continuousAt_const)
    (fun _ _ => ⟨mem_univ _,levels_open hy⟩)

end PeriodicFronts
