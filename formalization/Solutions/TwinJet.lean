module
public import Solutions.TwinSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform stretched derivative bounds for the two reciprocal slopes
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

def recSlope (g : ℝ → ℝ) (x : ℝ) := (B x*g x)⁻¹
def product (f g : ℝ → ℝ) (x : ℝ) := recSlope f x*recSlope g x
def stretch (g : ℝ → ℝ) (x : ℝ) := g (tanh x)

structure Admits (k K : ℝ) (C : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  smooth : Mix.Smooth g
  bounds : ∀ x ∈ openLevels, B x*g x ∈ Icc k K
  jets : ∃ r : ℝ, |r| ≤ K ∧ ∀ n ξ, |iteratedDeriv n
    (fun s => B (tanh s)*(g (tanh s)-r)) ξ| ≤ C n

variable {D' : ℕ → ℝ} {ι : Type*} {F G : ι → ℝ → ℝ}

theorem Admits.rec_smooth (h₀ : Admits k K D' g) (hk : 0 < k) :
    Mix.Smooth (recSlope g) :=
  (Mix.B_smooth.mul h₀.smooth).inv fun x hx => (hk.trans_le (h₀.bounds x hx).1).ne'

theorem Admits.reciprocal (h₀ : Admits k K D' g) (hk : 0 < k) (hx : x ∈ openLevels) :
    K⁻¹ ≤ recSlope g x ∧ 0 < recSlope g x := by
  have hp := hk.trans_le (h₀.bounds x hx).1
  exact ⟨inv_anti₀ hp (h₀.bounds x hx).2,inv_pos.mpr hp⟩

theorem rec_through (hk : 0 < k) (hK : 0 < K) (hD : ∀ n, 0 < D' n)
    (hf : ∀ i, Admits k K D' (F i)) :
    SpaceJet.Through 2 (fun i => stretch (recSlope (F i))) := by
  choose r hr he using fun i => (hf i).jets
  let U := fun i s => B (tanh s)*(F i (tanh s)-r i)
  have hu : SpaceJet.Through 2 U := by
    refine ⟨fun i => stretchWeight_smooth.mul
      (ContDiff.sub ?_ contDiff_const),fun n _ => SpaceJet.Growth.of_le (hD n) (fun i => he i n)⟩
    exact ((hf i).smooth.comp_contDiff stretch_smooth (fun x => stretch_mem x))
  let V := (fun (_ : ι) => stretchWeight)*(fun i _ => r i)
  have hv : SpaceJet.Through 2 V := (SpaceJet.weight_family 2).mul
    (SpaceJet.Through.scalar hK hr 2)
  let Z := fun i x => B (tanh x)*F i (tanh x)
  have hh : U+V = Z := by
    ext i x
    simp only [U,V,Z,Pi.add_apply,Pi.mul_apply,stretchWeight]
    ring
  have hz := hu.add hv
  rw [hh] at hz
  exact hz.inv hk fun i x => ((hf i).bounds _ (stretch_mem x)).1

theorem through_bound (hf : SpaceJet.Through 2 (fun i => stretch (F i))) :
    ∃ L : ℝ, 0 < L ∧ ∀ i x, |stretch (F i) x| ≤ L ∧
      |deriv (stretch (F i)) x|+|deriv (deriv (stretch (F i))) x| ≤ L := by
  obtain ⟨a,ha,he⟩ := hf.base
  obtain ⟨b,hb,hu⟩ := hf.bound 1 (by decide)
  obtain ⟨c,hc,hv⟩ := hf.bound 2 le_rfl
  rw [SpaceJet.dx_succ 1] at hv
  simp only [Pi.one_apply,mul_one,SpaceJet.dx_one] at he hu hv
  exact ⟨a+b+c,by positivity,fun i x =>
    ⟨(he i x).trans (by linarith only [hb,hc]),
      (add_le_add (hu i x) (hv i x)).trans (by linarith only [ha])⟩⟩

end Twin

end PeriodicFronts
