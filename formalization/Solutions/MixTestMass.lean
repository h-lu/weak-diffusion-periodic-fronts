module
public import Solutions.MixCutBulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Compactly truncated weighted masses and their actual time derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

def total (α b : ℝ) (f : ℝ → ℝ) := ∫ x in Icc (0:ℝ) b, test α b x * f x

theorem integrable (hb : b ∈ levels) (hf : ContinuousOn f openLevels) :
    IntegrableOn f (Icc 0 b) volume := (hf.mono (segment hb)).integrableOn_Icc

theorem test_int (α : ℝ) (hb : b ∈ levels) (hf : ContinuousOn f openLevels) :
    IntegrableOn (fun x => test α b x*f x) (Icc 0 b) volume :=
  integrable hb ((test_smooth α b).continuousOn.mul hf)

theorem total_mono (ha : 0 ≤ α) (hb : b ∈ levels) (hf : ContinuousOn f openLevels)
    (hg : ContinuousOn g openLevels) (hh : ∀ x ∈ Icc 0 b, f x ≤ g x) :
    total α b f ≤ total α b g :=
  setIntegral_mono_on (test_int α hb hf) (test_int α hb hg) measurableSet_Icc
    (fun _ hx => mul_le_mul_of_nonneg_left (hh _ hx) (test_nonneg ha hb hx.2))

theorem test_joint {S : Set ℝ} (α b : ℝ)
    (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (Function.uncurry (fun t x => test α b x*G t x)) (S ×ˢ openLevels) :=
  ((test_smooth α b).continuousOn.comp continuousOn_snd
    (show MapsTo Prod.snd (S ×ˢ openLevels) openLevels from fun _ hz => hz.2)).mul hc

theorem total_cont {S : Set ℝ} (α : ℝ) (hb : b ∈ levels)
    (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (fun t => total α b (G t)) S := by
  have hh := anchored_joint (test_joint α b hc)
  have hi : ContinuousOn (fun t => anchored (fun x => test α b x * G t x) b) S :=
    hh.comp (f := fun t : ℝ => (t,b)) (continuousOn_id.prodMk continuousOn_const)
      (show MapsTo (fun t => (t,b)) S (S ×ˢ openLevels) from fun _ ht => ⟨ht,levels_open hb⟩)
  simpa only [total,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb.1,
    anchored] using hi

theorem H_cont (e : ℝ) (hf : ContinuousOn f openLevels) :
    ContinuousOn (H e f) openLevels := (soft_cont e).comp_continuousOn hf

variable (F : Flow α k K l r)

def amount (e b t : ℝ) := total α b (H e (F.g t))

def forcing (b t : ℝ) := total α b (fun x => |F.j t x|)

theorem amount_cont (e : ℝ) (hb : b ∈ levels) : ContinuousOn (amount F e b) (Icc l r) :=
  total_cont (G := fun t => H e (F.g t)) α hb ((soft_cont e).comp_continuousOn F.cont)

theorem forcing_cont (hb : b ∈ levels) : ContinuousOn (forcing F b) F.regular :=
  total_cont (G := fun t x => |F.j t x|) α hb (F.smooth F.j (by simp)).continuousOn.abs

theorem amount_time (he : 0 < e) (hb : b ∈ levels) (ht : t ∈ F.regular) :
    HasDerivAt (amount F e b) (total α b (speed F e t)) t := by
  refine Radial.average_deriv (F := fun u x => test α b x*H e (F.g u) x)
    (D := fun u x => test α b x*speed F e u x)
    F.open_regular isCompact_Icc ht ?_ ?_ ?_
  · intro u hu
    exact (((test_smooth α b).continuousOn).mul (H_cont e (F.slice (F.incl hu)).cont)).mono
      (segment hb)
  · exact (test_joint α b (speed_cont F he)).mono (prod_mono Subset.rfl (segment hb))
  exact fun _ hu _ hx => (speed_time F he hu (segment hb hx)).const_mul _

end Kato

end Mix

end PeriodicFronts
