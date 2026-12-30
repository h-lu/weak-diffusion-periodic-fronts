module
public import Solutions.TrialResponses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous response primitives on the exterior including the capped endpoint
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


def cutWeight (l x : ℝ) := min 1 ((1-x)/l)

def weighted (f : Shape) (w : ℝ → ℝ) (p l x : ℝ) := cutWeight l x * response f w p x

def accumulated (f : Shape) (w : ℝ → ℝ) (p l y : ℝ) :=
  ∫ x in (0:ℝ)..y, weighted f w p l x

theorem cutWeight_cont (l : ℝ) : Continuous (cutWeight l) :=
  continuous_const.inf ((continuous_const.sub continuous_id').div_const _)

theorem cutWeight_mem (hl : 0 < l) (hx : x ≤ 1) : cutWeight l x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr hx) hl.le),min_le_left _ _⟩

theorem inside_closed (hy : y ∈ Icc (0:ℝ) 1) : Ico 0 y ⊆ levels :=
  Ico_subset_Ico_right hy.2

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem weighted_continuous (hp : 0 < p) (l : ℝ) :
    ContinuousOn (weighted f w p l) (Icc (0:ℝ) 1) :=
  (cutWeight_cont l).continuousOn.mul (response_space hf hw hp)

theorem weighted_int (hp : 0 < p) (l : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    IntegrableOn (weighted f w p l) (Ico 0 y) :=
  ((weighted_continuous hf hw hp l).integrableOn_compact isCompact_Icc).mono_set
    ((inside_closed hy).trans Ico_subset_Icc_self)

theorem primitive_input (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    IntegrableOn (fun x => min 1 ((1-x) / (trial d f w).W y p) * (trial d f w).response p x)
      (Ico 0 y) := by
  have he := ext_level hf hy
  apply (weighted_int hf hw hp ((trial d f w).W y p) he).congr_fun _ measurableSet_Ico
  intro x hx
  dsimp only
  rw [response_eq hf hw (inside_closed he hx) hp]
  rfl

theorem primitive_eq (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    (trial d f w).primitive p y = accumulated f w p ((trial d f w).W y p) y := by
  have he := ext_level hf hy
  rw [Trial.primitive,accumulated,intervalIntegral.integral_of_le he.1,← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
    rw [response_eq hf hw (inside_closed he hx) hp]
    rfl

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E} {P Y L : E → ℝ}

theorem accumulated_cont (hP : ContinuousOn P S) (hL : ContinuousOn L S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hl : ∀ e ∈ S, 0 < L e) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => accumulated f w (P e) (L e) (Y e)) S := by
  let I := Icc (0:ℝ) 1
  refine param_primitive (I := I) (F := fun e => weighted f w (P e) (L e)) hY
    (fun _ he => uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (hy _ he)) ?_
  have hc := response_cont hf hw (lift_first hP I) continuous_snd.continuousOn
    (fun _ h => hp _ h.1) (fun _ h => closed_mem h.2)
  exact (continuousOn_const.inf ((continuousOn_const.sub continuous_snd.continuousOn).div
    (lift_first hL I) (fun _ h => (hl _ h.1).ne'))).mul hc

theorem primitive_continuous (hn : Near d) (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun e => (trial d f w).primitive (P e) (Y e)) S :=
  (accumulated_cont hf hw hP (W_cont hn hf hw hY hP hy hp) hY hp
    (fun _ he => (W_bounds hn hf hw (hp _ he) (hy _ he)).1)
    (fun _ he => ext_level hf (hy _ he))).congr
      (fun _ he => primitive_eq hf hw (hp _ he) (hy _ he))

theorem primitive_p (hn : Near d) (hy : y ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun p => (trial d f w).primitive p y) (Ioi 0) :=
  primitive_continuous hf hw hn continuousOn_id continuousOn_const (fun _ h => h) (fun _ _ => hy)

end TrialFlow

end PeriodicFronts
