module
public import Solutions.GaugeClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common change of time through every landing and every subsequent arrival
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


structure Clock (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) : Prop where
  early : ∀ j, EqOn f (riseTime P (neutral H ε) H.P.z (H.left j) (H.a j)) (land H j)
  late : ∀ j, EqOn f (fieldTime P (neutral H ε)) (post H j)

theorem clock_exists (h : Reference H₀ W k K ε η) (P : Mode) :
    ∃ f, Clock H₀ ε P f := by
  let F := fun j => onArc P (neutral H₀ ε) H₀.P.z (H₀.left j) (H₀.a j)
  have he (j : ℤ) : (neutral H₀ ε).read H₀.P.z (H₀.a j) ≠ 0 :=
    read_ne h (j := j) (right_mem_Icc.mpr (time h j).1.le)
  have ha (j : ℤ) (t : ℝ) (ht : H₀.a j ≤ t) : F j t = fieldTime P (neutral H₀ ε) t :=
    arc_post P (he j) (h.pair j).fst.toIncoming ht
  have hb (j : ℤ) : F j (H₀.P.hit j) = fieldTime P (neutral H₀ ε) (H₀.P.hit j) := by
    have hu := read_ne h (j := j) (left_mem_Icc.mpr (time h j).1.le)
    exact (arc_land _ _ _ _ _ (time h j).1.le).trans
      (rise_start (I := H₀.left j) P hu (H₀.a j))
  obtain ⟨f,hf⟩ := h.fst.glue (F := F)
    (fun j => (ha j _ (time h j).2.le).trans (hb (j+1)).symm)
  refine ⟨f,fun j t ht => ?_,fun j t ht => ?_⟩
  · exact (hf j (show t ∈ H₀.P.legSet j from ⟨ht.1,ht.2.trans (time h j).2.le⟩)).trans
      (arc_land _ _ _ _ _ ht.2)
  exact (hf j (show t ∈ H₀.P.legSet j from ⟨(time h j).1.le.trans ht.1,ht.2⟩)).trans
    (ha j t ht.1)

structure Track (H : Twin.Coupling d) (W : Window) (k K ε η s : ℝ)
    (P : Mode) (f : ℝ → ℝ) : Prop extends Problem H W k K ε η s P, Clock H ε P f

theorem exists_track (h : Problem H₀ W k K ε η s P) :
    ∃ f, Track H₀ W k K ε η s P f := by
  obtain ⟨f,hf⟩ := clock_exists h.toReference P
  exact ⟨f,h,hf⟩

def matched (H : Twin.Coupling d) (ε : ℝ) (P : Mode) (f : ℝ → ℝ) :=
  P.change (neutral H ε) f

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem entry (j : ℤ) :
    f (H₀.P.hit j) = fieldTime P (neutral H₀ ε) (H₀.P.hit j) := by
  have hu := h.late (j-1) (right_mem_Icc.mpr (time h.toReference (j-1)).2.le)
  rwa [sub_add_cancel] at hu

theorem leave (j : ℤ) : f (H₀.a j) = fieldTime P (neutral H₀ ε) (H₀.a j) :=
  h.late j (left_mem_Icc.mpr (time h.toReference j).2.le)

theorem entry_zero (j : ℤ) : (matched H₀ ε P f).e (H₀.P.hit j) = 0 := by
  simp only [matched,Mode.change,h.entry]
  exact field_zero P (hit_ne h.toReference j)

theorem post_zero (ht : t ∈ post H₀ j) : (matched H₀ ε P f).e t = 0 := by
  simp only [matched,Mode.change,h.late j ht]
  exact field_zero P (field_ne h.toReference ht)

theorem leave_zero (j : ℤ) : (matched H₀ ε P f).e (H₀.a j) = 0 :=
  h.post_zero (left_mem_Icc.mpr (time h.toReference j).2.le)

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts
