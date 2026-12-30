module
public import Solutions.TwinSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The uniform weighted amplitude of a matched pair
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Coupling
variable {H : Coupling d}

abbrev light : ℝ := 1/4
theorem light_mem : light ∈ Ioo (0:ℝ) 1 := by norm_num [light]

theorem reduce_size (h₁ : SizeFinite light g) (h₂ : SizeFinite weight g) :
    levelSize weight g ≤ levelSize light g := by
  have hw (x : ℝ) (hx : x ∈ levels) : (1-x)^weight ≤ (1-x)^light :=
    Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (sub_le_self _ hx.1)
      (by norm_num [light,weight])
  refine add_le_add (setIntegral_mono_on h₂.1 h₁.1 measurableSet_Ico
    fun x hx => mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _))
    (csSup_le ⟨_,mem_image_of_mem _ zero_level⟩ ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact (mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)).trans
    (le_csSup h₁.2 (mem_image_of_mem (levelSup light g) hx))

def diff (H : Coupling d) (t y : ℝ) := centered H.Q.Q (H.f t) y - centered H.P.Q t y
def amp (H : Coupling d) := sSup (range fun t => levelSize light (H.diff t))
def ds (H : Coupling d) (t : ℝ) := sensor H.Q.Y (H.f t) - sensor H.P.Y t
def dE (H : Coupling d) (t : ℝ) := electric H.Q.Y (H.f t) - electric H.P.Y t
def dr (H : Coupling d) (t : ℝ) := shift H.Q.Q (H.f t) - shift H.P.Q t
def rate (H : Coupling d) (t : ℝ) := deriv H.f t - 1

def Control (H : Coupling d) (k K η M : ℝ) : Prop :=
  ∀ n, Estimate (k/2) (levelC k K) M η (root η) (H.left n) (H.right n)
    (H.a n) (H.b n) (H.c n) (H.e n) (H.j n) (H.o n) H.f

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem read₁ (t : ℝ) : View d k K (centered H.P.Q t) (sensor H.P.Y t)
    (shift H.P.Q t) (H.P.z t) := (h₀.frame₁ 0).read t

theorem read₂ (t : ℝ) : View d k K (centered H.Q.Q t) (sensor H.Q.Y t)
    (shift H.Q.Q t) (H.Q.z t) := (h₀.frame₂ 0).read t

theorem slice (t : ℝ) : Mix.Slice light (H.diff t) ∧
    levelSize light (H.diff t) ≤ 2*K*(1/light)+2*K :=
  (difference light_mem.1 (h₀.read₂ _).data (h₀.read₂ _).reg (h₀.read₁ t).data (h₀.read₁ t).reg)

theorem amp_bdd : BddAbove (range fun t => levelSize light (H.diff t)) := by
  refine ⟨2*K*(1/light)+2*K,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (h₀.slice t).2

theorem size_le (t : ℝ) : levelSize light (H.diff t) ≤ H.amp :=
  le_csSup h₀.amp_bdd (mem_range_self t)

theorem nonneg : 0 ≤ H.amp :=
  (Mix.size_nonneg (h₀.slice 0).1.finite).trans (h₀.size_le 0)

theorem leg_size (n : ℤ) (t : ℝ) : size (H.P.leg n) (H.Q.leg n) t (H.f t) ≤ H.amp :=
  (reduce_size (h₀.slice t).1.finite
    ((h₀.frame₁ n).finite (h₀.frame₂ n) t (H.f t)).1).trans (h₀.size_le t)

theorem control : H.Control k K η H.amp :=
  fun n => (physical_comparison h₀.left h₀.right (h₀.fst.on n) (h₀.snd.on n)
    (h₀.pair n) (fun t _ => h₀.leg_size n t)).estimate h₀.cond

theorem density (t : ℝ) (hy : y ∈ openLevels) :
    |B y*H.diff t y| ≤ 2*H.amp*Mix.power light y :=
  ((h₀.slice t).1.density_growth light_mem hy).trans
    (mul_le_mul_of_nonneg_right (by gcongr; exact h₀.size_le t) (Mix.power_pos _ hy).le)

end Good

end Coupling

end Twin

end PeriodicFronts
