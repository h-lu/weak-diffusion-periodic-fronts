module
public import Solutions.GridAccept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joining slabs whose endpoints are given in thousandths
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

def milli (i : ℕ) := i * 10^45
def tick (i : ℕ) := i * 10^38

theorem milli_val (i : ℕ) : val (milli i) = (i:ℝ)/1000 := by
  norm_num [val,milli,base]
  ring

def data (lo hi n sc ht dg rt cp rad tl steps a b : ℕ) : Slab :=
  ⟨milli lo,milli hi,n,tick sc,tick ht,tick dg,tick rt,tick cp,tick rad,tick tl,steps,tick a,tick b⟩

def Avoids (lo hi : ℕ) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃w : ℝ → ℝ⦄ ⦃G : ℝ → Shape⦄, Recur.Peak d w G →
    distance ((G 0).z sLow) ∈ Icc ((lo:ℝ)/1000) ((hi:ℝ)/1000) → False

theorem verify (n sc ht dg rt cp rad tl steps a b : ℕ)
    (hc : (data lo hi n sc ht dg rt cp rad tl steps a b).accept = true) :
    Avoids lo hi := by
  intro d w G hs hx
  refine accepted hs ?_ hc
  change distance ((G 0).z sLow) ∈ Icc (val (milli lo)) (val (milli hi))
  rwa [milli_val,milli_val]

theorem Avoids.join (ha : Avoids i j) (hb : Avoids j n) : Avoids i n := by
  intro d w G hs hx
  rcases le_total (distance ((G 0).z sLow)) ((j:ℝ)/1000) with h|h
  · exact ha hs ⟨hx.1,h⟩
  exact hb hs ⟨h,hx.2⟩

end Grid

end PeriodicFronts
