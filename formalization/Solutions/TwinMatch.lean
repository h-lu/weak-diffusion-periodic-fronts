module
public import Solutions.TwinGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A global matching of independent alternating solutions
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
variable {P Q : Series d}

def smallC (k K : ℝ) := nextC (k/2) (levelC k K)

structure Prepared (d : ℝ) (W V : Window) (k K ε η : ℝ) : Prop where
  pos : 0 < k
  upper : k ≤ 1
  big : 0 < K
  left : Ready d W k K ε η
  right : Ready d V k K ε η
  cond : Conditions (k/2) (levelC k K) η (root η)
  shrink : 2*smallC k K*(root η)^2 ≤ 1
  route : ∀ U, Run (k/2) η U → ∃ a b c, Route (k/2) η U a b c

theorem prepare (hs : floorS d < sLow) (W V : Window) :
    ∃ k K, Small (Prepared d W V k K) := by
  obtain ⟨k,K,hk,hu,hK,hr⟩ := ready_both hs W V
  have hz := sq_zero.const_mul (2*smallC k K)
  rw [mul_zero] at hz
  refine ⟨k,K,small_iff.mpr ?_⟩
  filter_upwards [hr.ev,(route_ev (half_pos hk)).ev,(conditions_ev (half_pos hk)
    (levelC k K)).ev,hz.eventually_lt_const one_pos] with p he hv hc hh
  exact ⟨hk,hu,hK,he.1,he.2,hc,hh.le,hv⟩

structure Coupling (d : ℝ) where
  P : Series d
  Q : Series d
  f : ℝ → ℝ
  a : ℤ → ℝ
  b : ℤ → ℝ
  c : ℤ → ℝ
  e : ℤ → ℝ
  j : ℤ → ℝ
  o : ℤ → ℝ

namespace Coupling

def left (H : Coupling d) (n : ℤ) := arc (side n) (H.P.leg n)
def right (H : Coupling d) (n : ℤ) := arc (side n) (H.Q.leg n)
def interior (H : Coupling d) (n : ℤ) := Ioo (H.P.hit n) (H.P.hit (n+1))
def regular (H : Coupling d) (t : ℝ) := ∃ n, t ∈ H.interior n ∧ t ≠ H.a n

structure Good (H : Coupling d) (W V : Window) (k K ε η : ℝ) : Prop
    extends Prepared d W V k K ε η where
  fst : H.P.Legal W ε η
  snd : H.Q.Legal V ε η
  pair : ∀ n, Passage.Pair (k/2) η (H.left n) (H.right n)
    (H.a n) (H.b n) (H.c n) (H.e n) (H.j n) (H.o n) H.f

theorem couple (hp : Prepared d W V k K ε η)
    (hy : Alternating W ε η Y) (hz : Alternating V ε η Z) :
    ∃ H : Coupling d, H.P.Y = Y ∧ H.Q.Y = Z ∧ H.Good W V k K ε η := by
  obtain ⟨P,rfl,h₁⟩ := Series.exists_of_alt hy hp.left.2.1 hp.left.2.2.2.2.1
  obtain ⟨Q,rfl,h₂⟩ := Series.exists_of_alt hz hp.left.2.1 hp.left.2.2.2.2.1
  choose a b c h₃ using fun n => hp.route _ (hp.left.run (h₁.on n))
  choose e j o h₄ using fun n => hp.route _ (hp.right.run (h₂.on n))
  choose F h₅ using fun n => sync (h₃ n) (h₄ n)
  obtain ⟨f,hf⟩ := h₁.glue (F := F) fun n => (h₅ n).stop.trans (h₅ (n+1)).start.symm
  exact ⟨⟨P,Q,f,a,b,c,e,j,o⟩,rfl,rfl,hp,h₁,h₂,fun n =>
    pair_congr ⟨h₅ n,h₃ n,h₄ n⟩ (hf n)⟩

namespace Good
variable {H : Coupling d} (h₀ : H.Good W V k K ε η)
include h₀

theorem visc : 0 < ε := h₀.left.2.1
theorem relax : 0 < η := h₀.left.2.2.2.2.1
theorem changed (n : ℤ) : H.f (H.P.hit n) = H.Q.hit n := (h₀.pair n).start
theorem continuous : Continuous H.f := h₀.fst.glue_cont fun n => (h₀.pair n).cont
theorem frame₁ (n : ℤ) : Frame k K ε η (H.P.leg n) := h₀.left.frame (h₀.fst.on n)
theorem frame₂ (n : ℤ) : Frame k K ε η (H.Q.leg n) := h₀.right.frame (h₀.snd.on n)
theorem orient (n : ℤ) : Side (side n) := side_of_on (h₀.fst.on n)

end Good
end Coupling

end Twin

end PeriodicFronts
