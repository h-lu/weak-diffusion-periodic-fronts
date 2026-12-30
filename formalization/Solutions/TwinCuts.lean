module
public import Solutions.TwinMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local finiteness of all changes of clock in physical and diffusion time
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

namespace Coupling
variable {H : Coupling d}

theorem regular_open (H : Coupling d) : IsOpen {t | H.regular t} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨n,ht,hu⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,eventually_ne_nhds hu] with x hx he
  exact ⟨n,hx,he⟩

namespace Good
variable (h₀ : H.Good W V k K ε η)
include h₀

theorem cuts (l r : ℝ) : ∃ s : Finset ℝ, ∀ t ∈ Icc l r, t ∉ s → H.regular t := by
  classical
  obtain ⟨m,hm⟩ := h₀.fst.contains l
  obtain ⟨p,hp⟩ := h₀.fst.contains r
  let S := Finset.Icc m p
  refine ⟨S.image H.P.hit ∪ S.image H.a,fun t ht hu => ?_⟩
  obtain ⟨n,hn⟩ := h₀.fst.contains t
  have hl := h₀.fst.inc.lt_iff_lt.mp ((hm.1.trans ht.1).trans_lt hn.2)
  have hr := h₀.fst.inc.lt_iff_lt.mp ((hn.1.trans ht.2).trans_lt hp.2)
  have hi : n ∈ S := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine ⟨n,⟨hn.1.lt_of_ne ?_,hn.2⟩,fun he => hu ?_⟩
  · intro he
    exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,hi,he⟩))
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n,hi,he.symm⟩)

theorem scaled_cuts (l r : ℝ) : ∃ s : Finset ℝ, ∀ t ∈ Icc l r, t ∉ s → H.regular (t/ε) := by
  classical
  obtain ⟨s,hs⟩ := h₀.cuts (l/ε) (r/ε)
  refine ⟨s.image (fun u => u*ε),fun t ht hu => hs _ ⟨div_le_div_of_nonneg_right ht.1
    h₀.visc.le,div_le_div_of_nonneg_right ht.2 h₀.visc.le⟩ fun h => hu ?_⟩
  exact Finset.mem_image.mpr ⟨_,h,div_mul_cancel₀ _ h₀.visc.ne'⟩

theorem rate_pos (ht : H.regular t) : DifferentiableAt ℝ H.f t ∧ 0 < deriv H.f t := by
  obtain ⟨n,ht,hu⟩ := ht
  exact (h₀.pair n).dpos ht hu

theorem translation (he : ∀ t, H.regular t → deriv H.f t = 1) (t : ℝ) :
    H.f t = t + H.f 0 := by
  have hh (a b : ℝ) (hab : a ≤ b) : H.f b-b = H.f a-a := by
    obtain ⟨s,hs⟩ := h₀.cuts a b
    refine Mix.propagate (fun t => H.f t-t = H.f a-a) s hab rfl ?_
    intro x hx y hy hxy h ho
    have hd (z : ℝ) (hz : z ∈ Ioo x y) : HasDerivAt H.f 1 z := by
      have hu := hs z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩ (h z hz)
      rw [← he z hu]
      exact (h₀.rate_pos hu).1.hasDerivAt
    obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope H.f (fun _ => 1) hxy
      h₀.continuous.continuousOn hd
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hz
    change H.f x-x = H.f a-a at ho
    change H.f y-y = H.f a-a
    linarith only [ho,hz]
  rcases le_total 0 t with ht|ht
  · linarith only [hh 0 t ht]
  linarith only [hh t 0 ht]

end Good

end Coupling

end Twin

end PeriodicFronts
