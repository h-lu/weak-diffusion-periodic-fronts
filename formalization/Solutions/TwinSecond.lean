module
public import Solutions.TwinTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure product has the frozen second-moment integral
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

theorem Coupling.Good.coef_time (h₀ : H.Good W V k K ε η) (hx : x ∈ levels) :
    Continuous (fun t => H.coef t x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h₀.coef_cont t (levels_open hx)).comp (x := t) (f := fun s => (s,x))
      (continuousAt_id.prodMk continuousAt_const)

def Coupling.squareTime (H : Coupling d) (l r x : ℝ) := ∫ t in Icc l r, H.coef t x

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem reindex (hσ : Tendsto σ atTop atTop) : (A.along σ).Valid W V k K :=
  ⟨⟨fun i => h₀.approach.1 (σ i),h₀.approach.2.1.comp hσ,h₀.approach.2.2.comp hσ⟩,
    fun i => h₀.good (σ i),fun i => h₀.pos (σ i)⟩

theorem coef_test (hs : Station d F) (T : ℕ → ℝ) (hx : x ∈ levels) :
    SampleIntegrand (A.primary T) 0 (fun i t => (A.H i).coef t x) (fun s => F.P s x^2) :=
  ⟨fun i => (h₀.good i).coef_time hx,⟨elliptic k,Eventually.of_forall
    (fun i t => (h₀.good i).coef_bound t (levels_open hx))⟩,(hs.valid.P_cont hx).pow 2,
    fun j hj b _ _ hv ht => (h₀.reindex hj).coef_limit (T := b) hs hv ht hx⟩

theorem square_time (hs : Station d F) (hw : Speed w) (N : ℕ → ℤ) (hx : x ∈ levels) :
    Tendsto (fun i => (A.H i).squareTime (A.start N i) (A.finish N i) x)
      atTop (𝓝 (F.travel w * F.second w x)) := by
  rw [Shape.second,mul_div_cancel₀ _ (hs.valid.travel_pos hw).ne']
  exact hs.transfer hw (h₀.primary_legal _) (h₀.sample_turn N) (h₀.coef_test hs _ hx)

theorem square_error (hs : Station d F) (hw : Speed w) (N : ℕ → ℤ) (hx : x ∈ levels) :
    Tendsto (fun i => (A.H i).densityMode (A.start N i) x *
      ((A.H i).squareTime (A.start N i) (A.finish N i) x - F.travel w*F.second w x))
      atTop (𝓝 0) := by
  have ht := (h₀.square_time hs hw N hx).sub_const (F.travel w*F.second w x)
  rw [sub_self] at ht
  exact small_mul_bounded ht (Eventually.of_forall fun i =>
    (h₀.good i).density_norm (h₀.pos i) _ hx)

end Family.Valid

end Twin

end PeriodicFronts
