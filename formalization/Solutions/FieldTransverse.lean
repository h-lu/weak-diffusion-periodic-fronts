module
public import Solutions.FieldTrap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical entry variations and exclusion of open sets of trapped data
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {U : Evolution d} {G : Set (X d)} {v : Ambient}

/-- A transverse direction in the actual D coordinate. -/
def crossing (v : Ambient) : Prop := 8*‖v.fst‖ < |v.snd|

theorem open_crossing : IsOpen {v | crossing v} :=
  isOpen_lt (continuous_const.mul (WithLp.continuous_fst 1 L1 ℝ).norm)
    (WithLp.continuous_snd 1 L1 ℝ).abs

def atTime (U : Evolution d) (t : ℝ) (x : X d) : Ambient :=
  (base (U (base x) t)).val

/-- Each nonempty open set in X admits two physical inputs with a
transverse difference at the specified positive time. -/
def transverse (U : Evolution d) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ G : Set (X d), IsOpen G → G.Nonempty →
    ∃ x ∈ G, ∃ y ∈ G, crossing (atTime U t x - atTime U t y)

theorem unscale {r : ℝ} (h : crossing (r • v)) : crossing v := by
  change 8 * ‖r • v.fst‖ < |r*v.snd| at h
  rw [norm_smul,Real.norm_eq_abs,abs_mul,mul_left_comm] at h
  exact lt_of_mul_lt_mul_left h (abs_nonneg _)

theorem pair_of_curve {f : ℝ → X d} (hf : ∀ᶠ r in 𝓝 (0:ℝ), f r ∈ G)
    (hd : HasDerivAt (fun r => atTime U t (f r)) v 0) (hv : crossing v) :
    ∃ x ∈ G, ∃ y ∈ G, crossing (atTime U t x - atTime U t y) := by
  have he := (hasDerivAt_iff_tendsto_slope.mp hd).eventually
    (open_crossing.mem_nhds (show v ∈ {w | crossing w} from hv))
  obtain ⟨r,hr,hu⟩ := (he.and (hf.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨f r,hu,f 0,hf.self_of_nhds,?_⟩
  rw [slope_def_module] at hr
  exact unscale hr

theorem no_open_trap (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hs : η ≤ 1/1120) (hu : transverse U) (N : ℕ) (hg : IsOpen G) (hne : G.Nonempty)
    (hi : G ⊆ base ⁻¹' trap U N) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := hu ((N:ℝ)+1) (by positivity) _ hg hne
  have hk := trap_graph h.1 hε hη hs (hi hx) (hi hy)
  dsimp only [gap] at hk
  rw [dist_eq_norm] at hk
  exact (not_lt.mpr hk) he

theorem dense_outside (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hs : η ≤ 1/1120) (hu : transverse U) (N : ℕ) :
    Dense (trap U N)ᶜ ∧ Dense (base ⁻¹' trap U N)ᶜ := by
  have he := fun {G : Set (X d)} (hg : IsOpen G) (hn : G.Nonempty)
    (hi : G ⊆ base ⁻¹' trap U N) => no_open_trap h hε hη hs hu N hg hn hi
  constructor
  · apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    obtain ⟨_,⟨x,_,rfl⟩,hx⟩ := (interior_denseD d).exists_mem_open isOpen_interior
      (nonempty_iff_ne_empty.mpr hn)
    exact he (isOpen_interior.preimage (continuous_base d)) ⟨x,hx⟩
      (preimage_mono interior_subset)
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra hn
  exact he isOpen_interior (nonempty_iff_ne_empty.mpr hn) interior_subset

end FieldCone
end PeriodicFronts
