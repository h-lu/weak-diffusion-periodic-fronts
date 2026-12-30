module
public import Solutions.TwinAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two matched samples have a common limiting observation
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

namespace Family

def primary (A : Family d) (T : ℕ → ℝ) : Sample d :=
  ⟨A.ε,A.η,T,fun i => (A.H i).P.Y,fun i => (A.H i).P.Q,fun i => (A.H i).P.z⟩

def secondary (A : Family d) (T : ℕ → ℝ) : Sample d :=
  ⟨A.ε,A.η,fun i => (A.H i).f (T i),
    fun i => (A.H i).Q.Y,fun i => (A.H i).Q.Q,fun i => (A.H i).Q.z⟩

def sensed (A : Family d) (T : ℕ → ℝ) (i : ℕ) := sensor (A.H i).P.Y (T i)

def other (A : Family d) (T : ℕ → ℝ) (i : ℕ) := sensor (A.H i).Q.Y ((A.H i).f (T i))

namespace Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem primary_legal (T : ℕ → ℝ) : (A.primary T).Legal W :=
  ⟨h₀.approach,fun i => ⟨(h₀.good i).fst.alt,(h₀.good i).fst.inv⟩⟩

theorem secondary_legal (T : ℕ → ℝ) : (A.secondary T).Legal V :=
  ⟨h₀.approach,fun i => ⟨(h₀.good i).snd.alt,(h₀.good i).snd.inv⟩⟩

theorem amp_bound (i : ℕ) : |(A.H i).amp| ≤ 2*K*(1/light)+2*K := by
  rw [abs_of_pos (h₀.pos i),amp]
  exact csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact ((h₀.good i).slice t).2)

theorem together (T : ℕ → ℝ) :
    Tendsto (fun i => (A.H i).ds (T i)) atTop (𝓝 0) := by
  have ht := small_mul_bounded (v := fun i => (A.H i).amp)
    (h₀.sensor_zero T) (Eventually.of_forall h₀.amp_bound)
  exact ht.congr fun i => mul_div_cancel₀ _ (h₀.pos i).ne'

theorem other_limit (ht : Tendsto (A.sensed T) atTop (𝓝 s)) :
    Tendsto (A.other T) atTop (𝓝 s) := by
  have hu := (h₀.together T).add ht
  rw [zero_add] at hu
  exact hu.congr fun i => sub_add_cancel _ _

theorem sensor_cluster (hs : floorS d < sLow) (T : ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ s ∈ band, Tendsto (A.sensed T ∘ σ) atTop (𝓝 s) := by
  have ha := h₀.primary_legal T
  have hh : ∀ᶠ i in atTop, A.sensed T i ∈ Icc (sLow-20*(1/2)) (sHigh+20*(1/2)) := by
    filter_upwards [ha.slab hs (by norm_num : (0:ℝ)<1/2) le_rfl] with i hi
    exact hi.sensor _ ((ha.2 i).1.2.1.2 (T i)).1
  obtain ⟨s,_,σ,hσ,hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  exact ⟨σ,hσ,s,(ha.along hσ).band_limit hs (t := T ∘ σ) hv,hv⟩

end Valid
end Family

end Twin

end PeriodicFronts
