module
public import Solutions.FrozenDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Verification of the frozen shape identities for every readout
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {k M s : ℝ} {f : Shape}

theorem low_band : sLow ∈ band := left_mem_Icc.mpr band_order.le
theorem high_band : sHigh ∈ band := right_mem_Icc.mpr band_order.le

namespace Readout
variable (h : Readout d k M f)
include h

theorem frozen : Frozen d f.u f.r f.z := by
  have hl := h.read _ low_band
  obtain ⟨hi,he⟩ := hl.centered_mass h.regular
  refine ⟨h.regular.smooth.continuousOn.mono levels_open,h.regular.inc,hi,he,
    h.radius_cont,h.level_cont,k,M,hl.pos,hl.M_pos,fun s hs => ?_⟩
  have hu := h.read s hs
  obtain ⟨hj,hr⟩ := hu.frozen_mass h.regular (a := f.r) rfl
  refine ⟨hu.slope,hj,hr,hu.level,?_,hu.observed_mass h.regular,h.radius_deriv hs⟩
  rw [Reading.frozen_eq h.regular (a := f.r) (s := s) rfl hu.level,hu.crossing]

theorem potential (hs : s ∈ band) (hy : y ∈ levels) :
    PeriodicFronts.potential (frozenInverse f.u f.r s) y = shapePotential f.u y := by
  obtain ⟨hi,hr⟩ := (h.read _ hs).frozen_mass h.regular (a := f.r) rfl
  exact potential_cost h.regular.smooth.continuousOn
    (Reading.frozen_eq h.regular (a := f.r) (s := s) rfl) hi hr hy

theorem profile (hy : y ∈ openLevels) : f.M y = shapePotential f.u y := by
  rw [Shape.M,h.potential low_band ⟨abs_nonneg _,abs_lt.mpr hy⟩]
  exact shapePotential_even h.regular.even hy

theorem valid : f.Valid d := by
  refine ⟨h.frozen,(shapePotential_smooth h.regular.smooth).congr (fun _ hy => h.profile hy),
    fun s hs y hy => ?_⟩
  have hr := h.read s hs
  rw [h.profile (levels_open hy),h.potential hs hy,← shapeCost_eq _ _ (levels_open hy)]
  exact ⟨rfl,hr.support h.regular hy,hr.active h.regular hy⟩

end Readout

namespace Plan.Sample.Legal
variable {W : Window} {A : Sample d} {G : ℝ → Shape}

theorem profile (h : A.Legal W) (i : ℕ) : ∃ n, FullProfile (A.ε i) (A.Y i) n :=
  (h.2 i).1.2.1.fullProfile (h.1.1 i).1 (h.1.1 i).2

theorem potential (h : A.Legal W) (i : ℕ) (t : ℝ) (hy : y ∈ openLevels) :
    A.M i t y = shapePotential (A.deviation i t) y := by
  obtain ⟨n,hn⟩ := h.profile i
  exact (h.2 i).2.potential_even hn _ hy

theorem slope (h : A.Legal W) (i : ℕ) (t : ℝ) : RegularSlope (A.deviation i t) := by
  obtain ⟨n,hn⟩ := h.profile i
  have hu := (h.2 i).2
  exact ⟨hu.centered_smooth hn _,fun _ hy => hu.centered_even hn _ hy,
    fun _ hx _ hy hxy => sub_le_sub ((hu.2.2 _).2.1 hx hy hxy) le_rfl⟩

theorem track (h : A.Legal W) (hg : ∀ τ, Readout d k M (G τ))
    (hc : SmoothLimit openLevels A.deviation (fun τ => (G τ).u)) :
    Tracks A G := by
  have hh : SmoothLimit openLevels A.M (fun τ => (G τ).M) :=
    hc.potential.congr isOpen_Ioo (fun i t _ hy => h.potential i t hy)
      (fun τ _ hy => (hg τ).profile hy)
  exact fun m a _ _ hb _ he => hh.box m a hb he

end Plan.Sample.Legal
end PeriodicFronts
