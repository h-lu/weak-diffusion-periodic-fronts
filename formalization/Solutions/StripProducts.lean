module
public import Solutions.TwoDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Products of strip-bounded functions and their spatial increments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {u v w : ST} {A : ℝ → ℝ}

theorem OnStrips.mul (hu : OnStrips u) (hv : OnStrips v) :
    OnStrips (fun t x => u t x * v t x) := by
  refine ⟨hu.cont.mul hv.cont,fun a b ha => ?_⟩
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  obtain ⟨N,hN,hn⟩ := hv.bounded a b ha
  refine ⟨M*N,by positivity,fun t ht x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hm t ht x) (hn t ht x) (abs_nonneg _) hM

theorem OnStrips.add (hu : OnStrips u) (hv : OnStrips v) :
    OnStrips (fun t x => u t x + v t x) := by
  refine ⟨hu.cont.add hv.cont,fun a b ha => ?_⟩
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  obtain ⟨N,hN,hn⟩ := hv.bounded a b ha
  exact ⟨M+N,by positivity,fun t ht x => (abs_add_le _ _).trans
    (add_le_add (hm t ht x) (hn t ht x))⟩

theorem OnStrips.coeff (h : ContinuousOn A (Ioi 0)) :
    OnStrips (fun t _ => A t) := by
  refine ⟨coefficient_cont h,fun a b ha => ?_⟩
  obtain ⟨M,hM,hm⟩ := coefficient_bdd h ha b
  exact ⟨M,hM,fun t ht _ => hm t ht⟩

theorem OnStrips.const (c : ℝ) : OnStrips (fun _ _ => c) := OnStrips.coeff continuousOn_const

theorem FluxIncrements.self (u : ST) : FluxIncrements u u :=
  fun _ _ _ => ⟨1,zero_le_one,fun t _ x y => by
    rw [one_mul]; exact le_add_of_nonneg_right (abs_nonneg _)⟩

theorem FluxIncrements.coeff (u : ST) (A : ℝ → ℝ) : FluxIncrements u (fun t _ => A t) :=
  fun _ _ _ => ⟨0,le_rfl,fun t _ x y => by simp⟩

theorem FluxIncrements.const (u : ST) (c : ℝ) : FluxIncrements u (fun _ _ => c) :=
  FluxIncrements.coeff u (fun _ => c)

theorem SpatialLip.increments (hv : SpatialLip v) (u : ST) : FluxIncrements u v := by
  intro a b ha
  obtain ⟨L,hL,hl⟩ := hv a b ha
  exact ⟨L,hL,fun t ht x y => (hl t ht x y).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (abs_nonneg _)) hL)⟩

theorem FluxIncrements.sub (hv : FluxIncrements u v) (hw : FluxIncrements u w) :
    FluxIncrements u (fun t x => v t x - w t x) := by
  intro a b ha
  obtain ⟨M,hM,hm⟩ := hv a b ha
  obtain ⟨N,hN,hn⟩ := hw a b ha
  refine ⟨M+N,by positivity,fun t ht x y => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hm t ht x y) (hn t ht x y))

theorem FluxIncrements.mul (hv : FluxIncrements u v) (hw : FluxIncrements u w)
    (h₁ : OnStrips v) (h₂ : OnStrips w) :
    FluxIncrements u (fun t x => v t x * w t x) := by
  intro a b ha
  obtain ⟨M,hM,hm⟩ := hv a b ha
  obtain ⟨N,hN,hn⟩ := hw a b ha
  obtain ⟨C,hC,hc⟩ := h₁.bounded a b ha
  obtain ⟨D,hD,hd⟩ := h₂.bounded a b ha
  refine ⟨C*N + D*M, by positivity,fun t ht x y => ?_⟩
  rw [show v t y*w t y - v t x*w t x =
    v t y*(w t y-w t x)+w t x*(v t y-v t x) by ring,add_mul,mul_assoc,mul_assoc D]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (hc t ht y) (hn t ht x y) (abs_nonneg _) hC)
    (mul_le_mul (hd t ht x) (hm t ht x y) (abs_nonneg _) hD)

end PeriodicFronts
