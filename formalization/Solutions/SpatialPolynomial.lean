module
public import Solutions.SlopeEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial differential polynomials of the scalar density

One differentiation of a flux of order k produces a flux of order k+1.
At order k its increments are controlled by those of the top derivative
and a linear spatial error from the lower derivatives.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {ε : ℝ} {A : ℝ → ℝ} {u g v w : ST} {n m : ℕ}

def spaceJet (u : ST) (j : ℕ) : ST := spatialD^[j] u

@[simp] theorem spaceJet_zero (u : ST) : spaceJet u 0 = u := rfl

theorem spaceJet_succ (u : ST) (n : ℕ) :
    spaceJet u (n+1) = spatialD (spaceJet u n) := Function.iterate_succ_apply' _ _ _

inductive SpacePolynomial (A : ℝ → ℝ) (u : ST) (n : ℕ) : ST → Prop where
  | const (c : ℝ) : SpacePolynomial A u n (fun _ _ => c)
  | field : SpacePolynomial A u n (fun t _ => A t)
  | coord {j : ℕ} (h : j ≤ n) : SpacePolynomial A u n (spaceJet u j)
  | add {f g : ST} (hf : SpacePolynomial A u n f) (hg : SpacePolynomial A u n g) :
      SpacePolynomial A u n (fun t x => f t x + g t x)
  | sub {f g : ST} (hf : SpacePolynomial A u n f) (hg : SpacePolynomial A u n g) :
      SpacePolynomial A u n (fun t x => f t x - g t x)
  | mul {f g : ST} (hf : SpacePolynomial A u n f) (hg : SpacePolynomial A u n g) :
      SpacePolynomial A u n (fun t x => f t x * g t x)

namespace SpacePolynomial

theorem mono (h : SpacePolynomial A u n g) (hn : n ≤ m) : SpacePolynomial A u m g := by
  induction h with
  | const c => exact .const _
  | field => exact .field
  | coord h => exact .coord (h.trans hn)
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb

theorem deriv (h : SpacePolynomial A u n g)
    (hd : ∀ j ≤ n, SpatialDeriv (spaceJet u j) (spaceJet u (j+1))) :
    ∃ w : ST, SpacePolynomial A u (n+1) w ∧ SpatialDeriv g w := by
  induction h with
  | const c => exact ⟨_,.const 0,fun _ _ x => hasDerivAt_const x c⟩
  | field => exact ⟨_,.const 0,fun t _ x => hasDerivAt_const x (A t)⟩
  | @coord j hj => exact ⟨_,.coord (Nat.succ_le_succ hj),hd j hj⟩
  | add _ _ ha hb =>
    obtain ⟨_,hp,hdp⟩ := ha
    obtain ⟨_,hq,hdq⟩ := hb
    exact ⟨_,hp.add hq,fun t ht x => (hdp t ht x).add (hdq t ht x)⟩
  | sub _ _ ha hb =>
    obtain ⟨_,hp,hdp⟩ := ha
    obtain ⟨_,hq,hdq⟩ := hb
    exact ⟨_,hp.sub hq,fun t ht x => (hdp t ht x).sub (hdq t ht x)⟩
  | mul hf hg ha hb =>
    obtain ⟨_,hp,hdp⟩ := ha
    obtain ⟨_,hq,hdq⟩ := hb
    exact ⟨_,(hp.mul (hg.mono (Nat.le_succ _))).add ((hf.mono (Nat.le_succ _)).mul hq),
      fun t ht x => (hdp t ht x).mul (hdq t ht x)⟩

theorem strips (h : SpacePolynomial A u n g) (hA : ContinuousOn A (Ioi 0))
    (hb : ∀ j ≤ n, OnStrips (spaceJet u j)) : OnStrips g := by
  induction h with
  | const c => exact .const _
  | field => exact .coeff hA
  | coord h => exact hb _ h
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb

end SpacePolynomial

theorem FluxIncrements.add (hv : FluxIncrements u v) (hw : FluxIncrements u w) :
    FluxIncrements u (fun t x => v t x + w t x) := by
  obtain h := hv.sub ((FluxIncrements.const u 0).sub hw)
  simpa only [zero_sub,sub_neg_eq_add] using h

theorem SpacePolynomial.increments (h : SpacePolynomial A u n g) (hA : ContinuousOn A (Ioi 0))
    (hb : ∀ j ≤ n, OnStrips (spaceJet u j))
    (hd : ∀ j < n, SpatialDeriv (spaceJet u j) (spaceJet u (j+1))) :
    FluxIncrements (spaceJet u n) g := by
  induction h with
  | const c => exact .const _ _
  | field => exact .coeff _ _
  | @coord j hj =>
    rcases hj.eq_or_lt with rfl|hl
    · exact .self _
    exact ((hb _ hl).lip_of_deriv (hd j hl)).increments _
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul hf hg ha hh => exact ha.mul hh (hf.strips hA hb) (hg.strips hA hb)

end PeriodicFronts
