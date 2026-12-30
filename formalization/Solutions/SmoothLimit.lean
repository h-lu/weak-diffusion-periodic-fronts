module
public import Solutions.DenseCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth compactness in one coordinate with continuous convergence in both
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

open SpaceJet
variable {s : Set ℝ} {F : ℕ → ST} {f : ST} {t x : ℝ}

def plane (s : Set ℝ) := (univ : Set ℝ) ×ˢ s

structure SmoothLimit (s : Set ℝ) (F : ℕ → ST) (f : ST) : Prop where
  seq : ∀ i t, ContDiffOn ℝ ∞ (F i t) s
  smooth : ∀ t, ContDiffOn ℝ ∞ (f t) s
  jets : ∀ n : ℕ, ContinuousLimit (plane s)
    (fun i => Function.uncurry (dx n (F i))) (Function.uncurry (dx n f))

theorem SmoothLimit.values (h : SmoothLimit s F f) :
    ContinuousLimit (plane s) (fun i => Function.uncurry (F i)) (Function.uncurry f) := by
  simpa only [dx_zero] using h.jets 0

theorem SmoothLimit.point (h : SmoothLimit s F f) (hx : x ∈ s) (t : ℝ) (n : ℕ) :
    Tendsto (fun i => iteratedDeriv n (F i t) x) atTop (𝓝 (iteratedDeriv n (f t) x)) :=
  (h.jets n).point (x := (t,x)) ⟨mem_univ _,hx⟩

theorem SmoothLimit.reindex (h : SmoothLimit s F f) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    SmoothLimit s (F ∘ j) f :=
  ⟨fun i => h.seq (j i),h.smooth,fun n => (h.jets n).reindex hj⟩

theorem SmoothLimit.of_all {g : ℕ → ST} (hs : ∀ i, Smooth (F i))
    (he : ∀ n, ContinuousLimit univ (fun i => Function.uncurry (dx n (F i)))
      (Function.uncurry (g n))) : SmoothLimit univ F (g 0) := by
  have hl (n : ℕ) (t : ℝ) :
      ContinuousLimit univ (fun i => dx n (F i) t) (g n t) :=
    (he n).compose (f := fun y : ℝ => (t,y))
      (fun _ _ => continuousAt_const.prodMk_nhds continuousAt_id) (mapsTo_univ _ _)
  have hd (n : ℕ) (t x : ℝ) : HasDerivAt (g n t) (g (n+1) t x) x := by
    apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (hl (n+1) t).locally _
      (fun _ hy => (hl n t).point hy) (mem_univ x)
    refine Eventually.of_forall fun i y _ => ?_
    rw [dx_succ,dx_one]
    exact ((hs i |>.diff n) t |>.differentiable (by simp) y).hasDerivAt
  have h₁ (n : ℕ) : dx n (g 0) = g n := by
    induction n with
    | zero => exact dx_zero _
    | succ n ih =>
      rw [dx_succ,ih]
      ext t x
      rw [dx_one]
      exact (hd _ _ _).deriv
  refine ⟨fun i t => (hs i t).contDiffOn,fun t => ?_,fun n => ?_⟩
  · apply ContDiff.contDiffOn
    apply contDiff_of_differentiable_iteratedDeriv
    intro m _ x
    change DifferentiableAt ℝ (dx m (g 0) t) x
    rw [h₁]
    exact (hd _ _ _).differentiableAt
  rw [h₁]
  exact (he n).mono (subset_univ _)

end PeriodicFronts
