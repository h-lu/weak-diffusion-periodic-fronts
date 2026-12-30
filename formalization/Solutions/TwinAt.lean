module
public import Solutions.TwinDensity
public import Solutions.AlternatingLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Readout and moving-level slope limits at arbitrary sampled origins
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

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

structure Station (d : ℝ) (F : Shape) : Prop where
  low : floorS d < sLow
  valid : F.Valid d
  fixed : ∀ G, Occurs d G → ∀ t, SameShape (G t) F

theorem station (hs : floorS d < sLow) (ha : Anchor d w F) (hr : RigidLimit d w F) :
    Station d F := ⟨hs,ha.valid,hr.1⟩

variable {Z₁ : Sample d} {X₁ : ℕ → ℝ}

theorem origin_time (Z₁ : Sample d) :
    Tendsto (fun i => Z₁.diffusionTime i (Z₁.origin i)) atTop (𝓝 0) := by
  simp only [Sample.diffusionTime,sub_self,mul_zero]
  exact tendsto_const_nhds

namespace Station
variable (hs : Station d F)
include hs

theorem read (ha : Z₁.Legal W) (hv : s ∈ band)
    (hh : Tendsto (fun i => sensor (Z₁.Y i) (Z₁.origin i)) atTop (𝓝 s)) :
    Tendsto (fun i => (shift (Z₁.Q i) (Z₁.origin i), Z₁.z i (Z₁.origin i))) atTop
      (𝓝 (F.r s,F.z s)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨l,hl,k,M,G,hg⟩ := (ha.reindex hj).compact_readout hs.low
  have he := hs.fixed G hg.occurs 0
  rw [← he.2.2.1 hv,← he.2.2.2 hv]
  exact ⟨l,hg.read_limit (origin_time _) hv (hh.comp (hj.comp hl.tendsto_atTop))⟩

theorem centered_limit (ha : Z₁.Legal W) (hx : x ∈ levels)
    (ht : Tendsto X₁ atTop (𝓝 x)) :
    Tendsto (fun i => centered (Z₁.Q i) (Z₁.origin i) (X₁ i)) atTop (𝓝 (F.u x)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨l,hl,k,M,G,hg⟩ := (ha.reindex hj).compact_readout hs.low
  have he := hs.fixed G hg.occurs 0
  rw [← he.2.1 hx]
  have hu := hg.smooth.values.along (x := ((0:ℝ),x)) ⟨mem_univ _,levels_open hx⟩ tendsto_id
    ((origin_time ((Z₁.along j).along l)).prodMk_nhds (ht.comp (hj.comp hl.tendsto_atTop)))
  simp only [Function.uncurry,id_eq,hg.legal.diffusion_eq] at hu
  exact ⟨l,hu⟩

theorem slope_limit (ha : Z₁.Legal W) (hv : s ∈ band)
    (hh : Tendsto (fun i => sensor (Z₁.Y i) (Z₁.origin i)) atTop (𝓝 s))
    (hx : x ∈ levels) (ht : Tendsto X₁ atTop (𝓝 x)) :
    Tendsto (fun i => Plan.slope (Z₁.Q i) (Z₁.origin i) (X₁ i)) atTop (𝓝 (F.u x+F.r s)) := by
  have hr : Tendsto (fun i => shift (Z₁.Q i) (Z₁.origin i)) atTop (𝓝 (F.r s)) :=
    (continuous_fst.tendsto _).comp (hs.read ha hv hh)
  exact ((hs.centered_limit ha hx ht).add hr).congr fun _ => sub_add_cancel _ _

end Station

end Twin

end PeriodicFronts
