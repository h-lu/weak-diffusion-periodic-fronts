module
public import Solutions.TwinZero
public import Solutions.PeriodicSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction of turn uniqueness to pairs of positive amplitude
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

structure Family (d : ℝ) where
  ε : ℕ → ℝ
  η : ℕ → ℝ
  H : ℕ → Coupling d

namespace Family
variable {A : Family d}

structure Valid (A : Family d) (W V : Window) (k K : ℝ) : Prop where
  approach : Approach A.ε A.η
  good : ∀ i, (A.H i).Good W V k K (A.ε i) (A.η i)
  pos : ∀ i, 0 < (A.H i).amp

def along (A : Family d) (σ : ℕ → ℕ) : Family d :=
  ⟨A.ε ∘ σ,A.η ∘ σ,A.H ∘ σ⟩

theorem Valid.along (h₀ : A.Valid W V k K) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (A.along σ).Valid W V k K :=
  ⟨⟨fun i => h₀.approach.1 (σ i),h₀.approach.2.1.comp hσ.tendsto_atTop,
    h₀.approach.2.2.comp hσ.tendsto_atTop⟩,fun i => h₀.good (σ i),fun i => h₀.pos (σ i)⟩

end Family

def NoFamily (d : ℝ) : Prop :=
  ∀ (W V : Window) (k K : ℝ) (A : Family d), A.Valid W V k K → False

theorem unique_of_noFamily (hs : floorS d < sLow) (h : NoFamily d) (W V : Window) :
    Small fun ε η => ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z →
      SameOrbit Y Z := by
  obtain ⟨k,K,hp⟩ := prepare hs W V
  have hh : Small fun ε η => ∀ H : Coupling d, H.Good W V k K ε η → ¬0 < H.amp := by
    apply small_of_no_bad_sequence
    intro u v ha hn
    simp only [not_forall,not_not] at hn
    choose H hg hu using hn
    exact h W V k K ⟨u,v,H⟩ ⟨ha,hg,hu⟩
  refine small_iff.mpr ?_
  filter_upwards [hp.ev,hh.ev] with p he hu Y Z hy hz
  obtain ⟨H,rfl,rfl,hg⟩ := Coupling.couple he hy hz
  exact hg.same_orbit (le_antisymm (le_of_not_gt (hu H hg)) hg.nonneg)

theorem turn_uniqueness_of_noFamily (h : ∀ d, floorS d < sLow → NoFamily d) :
    TurnUniquenessGoal := fun _ hs => unique_of_noFamily hs (h _ hs)

end Twin

end PeriodicFronts
