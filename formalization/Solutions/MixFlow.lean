module
public import Solutions.MixGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time strips with the exact exceptional times and uniform data of the reset equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

/-- The times where the differential equation is imposed. -/
def times (l r : ℝ) (cuts : Finset ℝ) := Ioo l r \ (↑cuts : Set ℝ)

theorem times_open (l r : ℝ) (cuts : Finset ℝ) : IsOpen (times l r cuts) :=
  isOpen_Ioo.sdiff cuts.finite_toSet.isClosed

def flux (a g : ℝ → ℝ) (x : ℝ) := B x ^ 2 * a x * g x

/-- All data are inherited from Plan.Reset and the numerical hypotheses of
MixingGoal. No continuity of the coefficients at a cut is imposed. -/
structure Flow (α k K l r : ℝ) where
  a : ST
  g : ST
  j : ST
  cuts : Finset ℝ
  M : ℝ
  exponent : α ∈ Ioo (0:ℝ) 1
  pos : 0 < k
  order : k ≤ K
  interval : l < r
  cont : ContinuousOn (Function.uncurry g) (Icc l r ×ˢ openLevels)
  smooth : ∀ v ∈ ({a,g,j} : Set ST),
    ContDiffOn ℝ ∞ (Function.uncurry v) (times l r cuts ×ˢ openLevels)
  integrable : IntegrableOn (fun t => levelSize α (j t)) (Icc l r)
  data : ∀ t ∈ Icc l r, Centered (g t) ∧ SizeFinite α (g t) ∧ levelSize α (g t) ≤ M ∧
    Centered (j t) ∧ SizeFinite α (j t) ∧ levelSize α (j t) ≤ M ∧
    (∀ y ∈ levels, g t (-y) = g t y ∧ a t (-y) = a t y ∧ j t (-y) = j t y) ∧
    (∀ ξ : ℝ, let u := fun x => a t (Real.tanh x)
      k ≤ u ξ ∧ u ξ ≤ K ∧ |deriv u ξ| + |deriv (deriv u) ξ| ≤ K)
  slices : ∀ t ∈ times l r cuts, ContDiffOn ℝ 2 (a t) openLevels ∧
    ContDiffOn ℝ 2 (g t) openLevels
  equation : ∀ t ∈ times l r cuts, ∀ y ∈ levels,
    HasDerivAt (fun b => g b y)
      (deriv (deriv (flux (a t) (g t))) y + 2*flux (a t) (g t) 0 + j t y) t

theorem of_reset (hα : α ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (hK : k ≤ K) (hl : l < r)
    (h : Plan.Reset α k K l r a G j) :
    ∃ F : Flow α k K l r, F.a = a ∧ F.g = G ∧ F.j = j := by
  obtain ⟨cuts,M,hc,hs,hi,hd,he⟩ := h
  exact ⟨⟨a,G,j,cuts,M,hα,hk,hK,hl,hc,hs,hi,hd,fun t ht =>
    ⟨(he t ht.1 ht.2).1,(he t ht.1 ht.2).2.1⟩,fun t ht =>
      (he t ht.1 ht.2).2.2⟩,rfl,rfl,rfl⟩

namespace Flow
variable (F : Flow α k K l r)

abbrev regular := times l r F.cuts

theorem incl : F.regular ⊆ Icc l r := fun _ ht => Ioo_subset_Icc_self ht.1

theorem open_regular : IsOpen F.regular := times_open _ _ _

theorem slice (ht : t ∈ Icc l r) : Slice α (F.g t) :=
  ⟨(F.data t ht).1,(F.data t ht).2.1,Radial.section_cont F.cont ht,
    fun _ hx => ((F.data t ht).2.2.2.2.2.2.1 _ hx).1⟩

theorem source (ht : t ∈ F.regular) : Slice α (F.j t) := by
  have hj := (F.data t (F.incl ht)).2.2.2
  exact ⟨hj.1,hj.2.1,Radial.section_cont
    (F.smooth F.j (by simp)).continuousOn ht,fun _ hx => (hj.2.2.2.1 _ hx).2.2⟩

theorem size_bound (ht : t ∈ Icc l r) : levelSize α (F.g t) ≤ F.M := (F.data t ht).2.2.1

theorem source_finite (ht : t ∈ Icc l r) : SizeFinite α (F.j t) := (F.data t ht).2.2.2.2.1

theorem M_nonneg : 0 ≤ F.M :=
  (size_nonneg (F.slice (left_mem_Icc.mpr F.interval.le)).finite).trans
    (F.size_bound (left_mem_Icc.mpr F.interval.le))

include F in
theorem K_pos : 0 < K := F.pos.trans_le F.order

end Flow

end Mix

end PeriodicFronts
