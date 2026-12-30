module
public import Solutions.ReadingLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Realization of limiting shapes from arbitrary physical samples
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ s : ℝ} {u : ST}

/-- Bounds and simultaneous convergence retained when extracting a realized shape. -/
structure SampleLimit (A : Sample d) (W : Window) (k M : ℝ) (G : ℝ → Shape) : Prop where
  legal : A.Legal W
  actual : ∀ᶠ i in atTop, ∀ t, Reading d k M (centered (A.Q i) t) (sensor (A.Y i) t)
    (shift (A.Q i) t) (A.z i t)
  readout : ∀ t, Readout d k M (G t)
  smooth : SmoothLimit openLevels A.deviation (fun t => (G t).u)

theorem Plan.Sample.Legal.diffusion_eq (h : A.Legal W) (i : ℕ) (t : ℝ) :
    A.deviation i (A.diffusionTime i t) = centered (A.Q i) t := by
  rw [deviation,h.physical_diffusion]

theorem Plan.Sample.Legal.limit_shape (h : A.Legal W)
    (hc : SmoothLimit openLevels A.deviation u)
    (he : ∀ᶠ i in atTop, ∀ t, Reading d k M (centered (A.Q i) t) (sensor (A.Y i) t)
      (shift (A.Q i) t) (A.z i t)) (τ : ℝ) :
    ∃ f : Shape, Readout d k M f ∧ f.u = u τ := by
  have hh (s : ℝ) : ∃ r z, s ∈ band → Reading d k M (u τ) s r z := by
    by_cases hs : s ∈ band
    · obtain ⟨b,ht,hb⟩ := h.sample_sensor τ hs
      obtain ⟨_,_,r,z,hr,_⟩ := hc.reading_subseq tendsto_id ht hb
        (r := fun i => shift (A.Q i) (b i)) (z := fun i => A.z i (b i))
        (d := d) (k := k) (M := M) (by
          filter_upwards [he] with i hi
          rw [id,h.diffusion_eq]
          exact hi _)
      exact ⟨r,z,fun _ => hr⟩
    exact ⟨0,0,fun h' => (hs h').elim⟩
  choose r z hr using hh
  exact ⟨⟨u τ,r,z⟩,⟨hc.regular h.slope τ,hr⟩,rfl⟩

theorem Plan.Sample.Legal.compact_readout (h : A.Legal W) (hs : floorS d < sLow) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ (k M : ℝ) (G : ℝ → Shape), SampleLimit (A.along i) W k M G := by
  obtain ⟨i,hi,g,hg⟩ := h.compact_deviation hs
  have hl := h.along hi
  obtain ⟨k,M,_,_,he⟩ := hl.readings hs
  choose G hG hu using hl.limit_shape hg he
  refine ⟨i,hi,k,M,G,hl,he,hG,?_⟩
  rwa [show (fun t => (G t).u) = g from funext hu]

namespace SampleLimit
variable (h : SampleLimit A W k M G)
include h

theorem valid (t : ℝ) : (G t).Valid d := (h.readout t).valid

theorem tracks : Tracks A G := h.legal.track h.readout h.smooth

theorem occurs : Occurs d G := ⟨h.valid,W,A,h.legal,h.tracks⟩

theorem along {j : ℕ → ℕ} (hj : StrictMono j) : SampleLimit (A.along j) W k M G :=
  ⟨h.legal.along hj,hj.tendsto_atTop.eventually h.actual,h.readout,
    h.smooth.reindex hj.tendsto_atTop⟩


theorem read_limit {b : ℕ → ℝ} (hb : Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ))
    (hs : s ∈ band) (hv : Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 s)) :
    Tendsto (fun i => (shift (A.Q i) (b i),A.z i (b i))) atTop
      (𝓝 ((G τ).r s,(G τ).z s)) := by
  refine h.smooth.reading_limit tendsto_id hb hv ?_ (h.readout τ).regular
    ((h.readout τ).read _ hs)
  filter_upwards [h.actual] with i hi
  rw [id,h.legal.diffusion_eq]
  exact hi _

end SampleLimit

theorem averaging_compact (d : ℝ) (hs : floorS d < sLow) :
    ∀ W : Window, ∀ A : Sample d, A.Legal W → ∃ i : ℕ → ℕ, StrictMono i ∧
      ∃ G : ℝ → Shape, (∀ τ, (G τ).Valid d) ∧ Tracks (A.along i) G := by
  intro W A h
  obtain ⟨i,hi,_,_,G,hG⟩ := h.compact_readout hs
  exact ⟨i,hi,G,hG.valid,hG.tracks⟩

end PeriodicFronts
