module
public import Solutions.GreenPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise derivatives extracted from the integral kernel of an actual Past solution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

def weighted (h : ℝ → ℝ) (x : ℝ) := B x * h x

def flux (h : ℝ → ℝ) (x : ℝ) := -2*x*h x + B x*deriv h x

/-- The smooth density reconstructed from h. It need not equal the supplied
integrable g at individual points. -/
def dual (h : ℝ → ℝ) (x : ℝ) :=
  h x + 2*x*deriv h x - B x*deriv (deriv h) x/2

def Smooth (h : ℝ → ℝ) := ∀ x ∈ levels, ContDiffAt ℝ ∞ h x

structure Slice (h g : ℝ → ℝ) (C : ℝ) : Prop extends Source g C where
  regular : Smooth h
  integral : ∀ x ∈ levels, h x = ∫ y in levels, Plan.K x y * g y

theorem Smooth.d (hf : Smooth f) (hx : x ∈ levels) : HasDerivAt f (deriv f x) x :=
  ((hf x hx).differentiableAt (by simp)).hasDerivAt

theorem Smooth.diff (hf : Smooth f) : Smooth (deriv f) :=
  fun _ hx => smooth_derivAt (hf _ hx)

theorem Smooth.cont (hf : Smooth f) : ContinuousOn f levels :=
  fun _ hx => (hf _ hx).continuousAt.continuousWithinAt

theorem Smooth.weighted (hf : Smooth f) (hx : x ∈ levels) :
    HasDerivAt (Green.weighted f) (flux f x) x :=
  (B_deriv x).fun_mul (hf.d hx)

theorem Smooth.flux_deriv (hf : Smooth f) (hx : x ∈ levels) :
    HasDerivAt (flux f) (-2*dual f x) x := by
  have hd := hf.d hx
  refine ((((hasDerivAt_id' x).const_mul (-2:ℝ)).fun_mul hd).fun_add
      ((B_deriv x).fun_mul (hf.diff.d hx))).congr_deriv ?_
  unfold dual
  ring

theorem Smooth.dual_cont (hf : Smooth f) : ContinuousOn (dual f) levels :=
  (hf.cont.add ((continuousOn_const.mul (continuousOn_id' levels)).mul hf.diff.cont)).sub
    ((B_cont.continuousOn.mul hf.diff.diff.cont).div_const _)

theorem dual_identity (f : ℝ → ℝ) (x : ℝ) :
    B x * dual f x = B x*f x - L₀ f x/2 := by
  unfold dual L₀
  ring

namespace Slice
variable (hs : Slice h g C)
include hs

theorem recovers : EqOn (weighted h) (value g) levels := by
  intro x hx
  have hp := B_pos (levels_open hx)
  rw [weighted,hs.integral x hx,hs.toSource.representation hx,mul_div_cancel₀ _ hp.ne']

theorem flux_eq : EqOn (flux h) (fun x => -2*prior g x) levels :=
  fun _ hx => hs.toSource.first hs.recovers hx (hs.regular.weighted hx)

theorem zero_flux : flux h 0 = 0 := by
  rw [hs.flux_eq zero_level]
  simp [prior]

theorem dual_le (hx : x ∈ levels) : |dual h x| ≤ major C x := by
  have he := hs.toSource.second hs.flux_eq hx (hs.regular.flux_deriv hx)
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  exact le_of_mul_le_mul_left he (by norm_num : (0:ℝ)<2)

end Slice

end Green

theorem Plan.Past.slices {F : Shape} {w : ℝ → ℝ} {h g : ℝ → ℝ → ℝ}
    (hp : Past F w h g) : ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Iic (0:ℝ), Green.Slice (h t) (g t) C := by
  obtain ⟨C,hC,hp'⟩ := hp.2
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨hi,_,_,hr⟩ := hp' t ht
  refine ⟨⟨hC,hi,fun _ hx => (hr _ hx).2.1⟩,?_,fun _ hx => (hr _ hx).2.2.2.1⟩
  have hh : ContDiffOn ℝ ∞ (h t) openLevels :=
    hp.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)
  exact fun _ hx => hh.contDiffAt (isOpen_Ioo.mem_nhds (levels_open hx))

end PeriodicFronts
