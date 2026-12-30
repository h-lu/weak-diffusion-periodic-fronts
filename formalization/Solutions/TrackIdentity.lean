module
public import Solutions.ShapeIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Independence of the extracted shape from further extractions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Plan
variable {f g : Shape} {A : Sample d} {W : Window} {G H : ℝ → Shape} {w : ℝ → ℝ}

theorem Tracks.along (h : Tracks A G) {i : ℕ → ℕ} (hi : StrictMono i) :
    Tracks (A.along i) G :=
  fun k a ha b hb δ hd => hi.tendsto_atTop.eventually (h k a ha b hb δ hd)

theorem Tracks.point (h : Tracks A G) (τ : ℝ) (hy : y ∈ levels) :
    Tendsto (fun i => A.M i τ y) atTop (𝓝 ((G τ).M y)) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [h 0 (|τ|+1) (by positivity) _ hy _ hd] with i hi
  rw [Real.dist_eq]
  simpa only [iteratedDeriv_zero] using hi τ
    (abs_le.mp (by linarith : |τ| ≤ |τ|+1)) y ⟨hy.1,le_rfl⟩

theorem Tracks.same (h : Tracks A G) (h' : Tracks A H) (hg : ∀ τ, (G τ).Valid d)
    (hh : ∀ τ, (H τ).Valid d) (τ : ℝ) : SameShape (G τ) (H τ) :=
  (hg τ).same (hh τ) fun _ hy => tendsto_nhds_unique (h.point τ hy) (h'.point τ hy)

namespace SameShape
variable (h : SameShape f g)
include h

theorem symm : SameShape g f :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem trans {u : Shape} (h' : SameShape g u) : SameShape f u :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.1.trans h'.2.2.1,h.2.2.2.trans h'.2.2.2⟩

theorem jac : EqOn f.j g.j band := by
  intro s hs
  rw [Shape.j,Shape.j,h.2.2.2 hs]

theorem press (hy : y ∈ levels) {s : ℝ} (hs : s ∈ band) : f.P s y = g.P s y := by
  rw [Shape.P,Shape.P,h.2.1 hy,h.2.2.1 hs]

theorem duration (w : ℝ → ℝ) : f.travel w = g.travel w :=
  setIntegral_congr_fun measurableSet_Icc fun _ hs => congrArg (_ * ·) (h.jac hs)

theorem mean (w : ℝ → ℝ) (hy : y ∈ levels) : f.mean w y = g.mean w y := by
  rw [Shape.mean,Shape.mean,h.duration]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [h.jac hs,h.press hy hs]

end SameShape

theorem Averaged.congr (h : Averaged w G) (he : ∀ t, SameShape (G t) (H t)) :
    Averaged w H := by
  intro τ
  obtain ⟨ht,hi,hj⟩ := h τ
  have hτ := he τ
  rw [← hτ.duration]
  refine ⟨ht,hi.congr_fun (fun s hs => congrArg (_ * ·) (hτ.jac hs)) measurableSet_Icc,
    fun y hy => ⟨(hj _ hy).1.congr_fun ?_ measurableSet_Icc,?_⟩⟩
  · intro s hs
    dsimp only
    rw [hτ.jac hs,hτ.press hy hs]
  rw [← hτ.mean w hy,← hτ.mean w zero_level]
  exact (hj _ hy).2.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).1.symm hy)

end Plan
end PeriodicFronts
