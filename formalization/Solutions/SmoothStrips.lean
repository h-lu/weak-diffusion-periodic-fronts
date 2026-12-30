module
public import Solutions.SpatialPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# All positive-time spatial derivatives and their evolution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t : ℝ} {A : ℝ → ℝ} {u : ST} {n : ℕ}

structure StripOrder (ε : ℝ) (A : ℝ → ℝ) (u : ST) (n : ℕ) : Prop where
  strips : ∀ j ≤ n, OnStrips (spaceJet u j)
  dx : ∀ j < n, SpatialDeriv (spaceJet u j) (spaceJet u (j+1))
  equation : ∃ g, SpacePolynomial A u n g ∧ Restarts ε (spaceJet u n) g

theorem StripOrder.succ (h : StripOrder ε A u n) (hε : 0 < ε) (hA : ContinuousOn A (Ioi 0)) :
    StripOrder ε A u (n+1) := by
  obtain ⟨g,hg,he⟩ := h.equation
  have hn := h.strips n le_rfl
  have hv := hg.strips hA h.strips
  obtain ⟨hs,hd⟩ := he.smooth hε hn hv (hg.increments hA h.strips h.dx)
  rw [← spaceJet_succ] at hs hd
  have hb : ∀ j ≤ n+1, OnStrips (spaceJet u j) := by
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact hs
    exact h.strips j (Nat.le_of_lt_succ hl)
  have hd' : ∀ j ≤ n, SpatialDeriv (spaceJet u j) (spaceJet u (j+1)) := by
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact hd
    exact h.dx j hl
  obtain ⟨k,hk,hk'⟩ := hg.deriv hd'
  exact ⟨hb,fun j hj => hd' j (Nat.le_of_lt_succ hj),k,hk,
    he.deriv hε hn hv hs (hk.strips hA hb) hd hk'⟩

theorem Restarts.all_orders (h : Restarts ε u (flux A u)) (hε : 0 < ε)
    (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u) (n : ℕ) : StripOrder ε A u n := by
  induction n with
  | zero =>
    refine ⟨fun j hj => ?_,fun j hj => absurd hj (Nat.not_lt_zero _),flux A u,?_,h⟩
    · rwa [Nat.eq_zero_of_le_zero hj,spaceJet_zero]
    have hi : SpacePolynomial A u 0 u := .coord (le_refl 0)
    exact SpacePolynomial.field.mul (hi.mul ((SpacePolynomial.const 1).sub hi))
  | succ _ ih => exact ih.succ hε hA

theorem spaceJet_iterated (u : ST) (n : ℕ) (t : ℝ) :
    spaceJet u n t = iteratedDeriv n (u t) := by
  rw [iteratedDeriv_eq_iterate]
  induction n with
  | zero => rfl
  | succ n ih => rw [spaceJet_succ,spatialD,ih,Function.iterate_succ_apply']

def SmoothStrips (ε : ℝ) (A : ℝ → ℝ) (u : ST) : Prop := ∀ n, StripOrder ε A u n

namespace SmoothStrips

theorem strips (h : SmoothStrips ε A u) (n : ℕ) : OnStrips (spaceJet u n) :=
  (h n).strips _ le_rfl

theorem dx (h : SmoothStrips ε A u) (n : ℕ) :
    SpatialDeriv (spaceJet u n) (spaceJet u (n+1)) := (h (n+1)).dx _ (lt_add_one _)

theorem regular (h : SmoothStrips ε A u) (n : ℕ) : SpatialRegular (spaceJet u n) := by
  have h₁ := h.strips (n+1)
  have h₂ := h.strips (n+2)
  have hd₁ := h.dx n
  have hd₂ := h.dx (n+1)
  simp only [spaceJet_succ] at h₁ h₂ hd₁ hd₂
  exact ⟨h.strips n,h₁,h₂,hd₁,hd₂⟩

theorem time (h : SmoothStrips ε A u) (hε : 0 < ε) (hA : ContinuousOn A (Ioi 0)) (n : ℕ) :
    ∃ g, SpacePolynomial A u (n+2) g ∧
      ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r => spaceJet u n r x) (g t x) t := by
  obtain ⟨v,hv,he⟩ := (h n).equation
  obtain ⟨w,hw,hd⟩ := hv.deriv fun j _ => h.dx j
  refine ⟨_,(hw.mono (Nat.le_succ _)).add
    ((SpacePolynomial.const ε).mul (.coord (le_refl (n+2)))),?_⟩
  intro t ht x
  rw [spaceJet_succ u (n+1),spaceJet_succ u n]
  exact he.classical_of_flux hε (h.regular n) (hv.strips hA (h n).strips)
    (hw.strips hA (h (n+1)).strips) hd ht x

theorem smooth (h : SmoothStrips ε A u) (ht : 0 < t) : ContDiff ℝ ∞ (u t) := by
  have hall (k : ℕ) : ∀ n, ContDiff ℝ (k : ℕ∞ω) (spaceJet u n t) := by
    induction k with
    | zero => exact fun n => contDiff_zero.mpr ((h.strips n).space ht)
    | succ k ih =>
      intro n
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun x => (h.dx n _ ht x).differentiableAt,by simp,?_⟩
      simpa only [spaceJet_succ,spatialD] using ih (n+1)
  exact contDiff_infty.mpr fun k => hall k 0

end SmoothStrips

theorem evolveN_smoothStrips (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    SmoothStrips ε (amplitude hε hη q) (evolveN hε hη q) :=
  (evolveN_restarts hε hη q).all_orders hε
    ((amplitude_cont hε hη q).mono Ioi_subset_Ici_self) (evolveN_strips hε hη q)

theorem evolveN_smooth (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    ContDiff ℝ ∞ (evolveN hε hη q t) := (evolveN_smoothStrips hε hη q).smooth ht

end PeriodicFronts
