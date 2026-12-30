module
public import Solutions.TrialInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the reciprocal inverse for all observed clocks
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


structure Curve (d : ℝ) (w : ℝ → ℝ) (G : ℝ → Shape) : Prop where
  valid : ∀ t, (G t).Valid d
  speed : Speed w
  shifts : ContinuousOn (fun u : ℝ × ℝ => disp (G u.1) u.2) (plane band)
  density : ContinuousOn (fun u : ℝ × ℝ => w u.2 * (G u.1).j u.2) (plane band)

theorem constant_curve (hf : f.Valid d) (hw : Speed w) : Curve d w (fun _ => f) :=
  ⟨fun _ => hf,hw,(disp_cont hf).comp continuous_snd.continuousOn (fun _ h => h.2),
    (hf.travel_cont hw).comp continuous_snd.continuousOn fun _ h => h.2⟩

theorem sample_curve (h : SampleLimit A W k M G) (hw : Speed w) : Curve d w G :=
  ⟨h.valid,hw,((Trajectory.observation h).fst.sub
    ((shift_cont h low_band).comp continuous_fst).continuousOn).div_const _,Trajectory.density h hw⟩

namespace Curve
variable (h : Curve d w G)
include h

theorem travel : Continuous (fun t => (G t).travel w) :=
  continuousOn_univ.mp (cont_interval (F := fun t s => w s * (G t).j s) band_order.le h.density)

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L R : E → ℝ}

theorem shifted (hL : ContinuousOn L S) :
    ContinuousOn (fun u : E × ℝ => disp (G (L u.1)) u.2) (S ×ˢ band) :=
  h.shifts.comp ((hL.comp (s := S ×ˢ band) continuous_fst.continuousOn
    (fun _ h => h.1)).prodMk continuous_snd.continuousOn) fun _ hh => ⟨mem_univ _,hh.2⟩

theorem averaged (hL : ContinuousOn L S)
    {F : E → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry F) (S ×ˢ band)) :
    ContinuousOn (fun e => avg (G (L e)) w (F e)) S := by
  have h₁ : ContinuousOn (fun u : E × ℝ => w u.2 * (G (L u.1)).j u.2) (S ×ˢ band) :=
    h.density.comp ((hL.comp (s := S ×ˢ band) continuous_fst.continuousOn
      (fun _ h => h.1)).prodMk continuous_snd.continuousOn) fun _ hh => ⟨mem_univ _,hh.2⟩
  exact (cont_interval (F := fun e s => w s * (G (L e)).j s * F e s)
    band_order.le (h₁.mul hc)).div (h.travel.comp_continuousOn hL)
      fun _ _ => ((h.valid _).travel_pos h.speed).ne'

theorem reciprocal (hL : ContinuousOn L S) (hY : ContinuousOn Y S)
    (hR : ContinuousOn R S) (hb : ∀ e ∈ S, 0 ≤ Y e) (hv : ∀ e ∈ S, 0 < R e) :
    ContinuousOn (fun u : E × ℝ => recip (G (L u.1)) (Y u.1) (R u.1) u.2) (S ×ˢ band) :=
  continuousOn_const.div ((hR.comp (s := S ×ˢ band) continuous_fst.continuousOn (fun _ h => h.1)).add
    ((hY.comp (s := S ×ˢ band) continuous_fst.continuousOn (fun _ h => h.1)).mul (h.shifted hL)))
    fun _ h' => (denom_pos (h.valid _) (hb _ h'.1) (hv _ h'.1) h'.2).ne'

theorem inv (hL : ContinuousOn L S) (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hb : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => inverse (G (L e)) w (Y e) (P e)) S := by
  refine cont_anti_root (F := fun e => mean (G (L e)) w (Y e)) isOpen_Ioi hP
    (fun _ he => mean_anti (h.valid _) h.speed (hb _ he).1) (fun v hv => ?_)
    (fun _ he => solve (h.valid _) h.speed (hb _ he) (hp _ he))
  exact h.averaged (F := fun e => recip (G (L e)) (Y e) v) hL
    (h.reciprocal hL hY continuousOn_const (fun _ he => (hb _ he).1) (fun _ _ => hv))

theorem vel (hL : ContinuousOn L S) (hY : ContinuousOn Y S) (hP : ContinuousOn P S)
    (hy : ∀ e ∈ S, Y e ∈ openLevels) (hp : ∀ e ∈ S, 0 < P e) :
    ContinuousOn (fun e => velocity (G (L e)) w (Y e) (P e)) S :=
  (h.inv hL (B_cont.comp_continuousOn hY) hP (fun _ h => B_mem (hy _ h)) hp).div
    (B_cont.comp_continuousOn hY) fun _ h => (B_pos (hy _ h)).ne'

end Curve

end TrialFlow

end PeriodicFronts
