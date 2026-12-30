module
public import Solutions.RecurRealized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attainment of a continuous shape functional on realized complete trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {P : ℕ → ℝ → Shape} {J : Shape → ℝ}

/-- The readout bounds are retained on every time slice. -/
structure Converges (d k M : ℝ) (P : ℕ → ℝ → Shape) (G : ℝ → Shape) : Prop where
  reads : ∀ i t, Readout d k M (P i t)
  read : ∀ t, Readout d k M (G t)
  smooth : SmoothLimit openLevels (fun i t => (P i t).u) (fun t => (G t).u)

def atZero (d : ℝ) (W : Window) (k M : ℝ) (J : Shape → ℝ) : Set ℝ :=
  {x | ∃ G, Family d W k M G ∧ J (G 0) = x}

theorem values_compact (hs : floorS d < sLow)
    (hc : ∀ P G, Converges d k M P G →
      Tendsto (fun i => J (P i 0)) atTop (𝓝 (J (G 0)))) (W : Window) :
    IsCompact (atZero d W k M J) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  change ∀ i, ∃ G, Family d W k M G ∧ J (G 0) = u i at hu
  choose P hP he using hu
  obtain ⟨i,hi,U,hU,h⟩ := compact hs hP
  refine ⟨J (U 0),⟨U,hU,rfl⟩,i,hi,?_⟩
  exact (hc (P ∘ i) U ⟨fun j => (hP _).read,hU.read,h⟩).congr'
    (Eventually.of_forall fun j => he (i j))

theorem Family.extreme (h : Family d W k M G) (hs : floorS d < sLow)
    (hc : ∀ P G, Converges d k M P G →
      Tendsto (fun i => J (P i 0)) atTop (𝓝 (J (G 0)))) :
    ∃ U, Family d W k M U ∧
      ∀ V, Family d W k M V → ∀ t, J (V t) ≤ J (U 0) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hh⟩ := (values_compact hs hc W).exists_isMaxOn
    ⟨J (G 0),G,h,rfl⟩ continuousOn_id
  refine ⟨U,hU,fun V hV t => ?_⟩
  exact hh (show J (V t) ∈ atZero d W k M J from
    ⟨_,hV.translate t,by rw [add_zero]⟩)

theorem Converges.observation (h : Converges d k M P G)
    {i : ℕ → ℕ} {r b : ℕ → ℝ} (hi : Tendsto i atTop atTop)
    (hr : Tendsto r atTop (𝓝 t)) (hs : s ∈ band)
    (hb : Tendsto b atTop (𝓝 s)) (he : ∀ j, b j ∈ band) :
    Tendsto (fun j => ((P (i j) (r j)).r (b j),(P (i j) (r j)).z (b j)))
      atTop (𝓝 ((G t).r s,(G t).z s)) :=
  h.smooth.reading_limit hi hr hb
    (Eventually.of_forall fun j => (h.reads _ _).read _ (he j))
    (h.read _).regular ((h.read _).read _ hs)

theorem Converges.at_band (h : Converges d k M P G) (t : ℝ) (hs : s ∈ band) :
    Tendsto (fun j => ((P j t).r s,(P j t).z s)) atTop (𝓝 ((G t).r s,(G t).z s)) :=
  h.observation tendsto_id tendsto_const_nhds hs tendsto_const_nhds (fun _ => hs)

end Recur

end PeriodicFronts
