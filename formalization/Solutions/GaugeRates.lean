module
public import Solutions.GaugeCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact left clock rate on both closed right endpoints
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


theorem interpolate_deriv (hi : Incoming m η I a) (u v t : ℝ) :
    HasDerivAt (interpolate I a u v) ((v-u)/I.rise a*I.v t) t := by
  have hd := hi.dphase t
  refine (((hd.const_sub 1).mul_const u).fun_add (hd.mul_const v)).congr_deriv ?_
  ring

namespace Track
variable (h : Track H₀ W k K ε η s P f)
include h

theorem read_affine (ht : t ∈ land H₀ j) :
    let g := (matched H₀ ε P f).read H₀.P.z
    g t = interpolate (H₀.left j) (H₀.a j) (g (H₀.P.hit j)) (g (H₀.a j)) t := by
  have he := rise_read P (H₀.left j) (H₀.a j) (read_ne h.toReference ht)
  simp only [matched,interpolate,Mode.read,Mode.change,h.early j ht,h.entry,h.leave]
  exact he

theorem affine (ht : t ∈ land H₀ j) :
    let g := Zv H₀ ε P f j
    g t = interpolate (H₀.left j) (H₀.a j) (g (H₀.P.hit j)) (g (H₀.a j)) t := by
  simp only [Zv,height]
  rw [h.read_affine ht]
  unfold interpolate
  ring

theorem rate_land (ht : t ∈ Ioc (H₀.P.hit j) (H₀.a j)) :
    let g := Zv H₀ ε P f j
    let U := H₀.left j
    Vv H₀ ε P f j t + rate f t*U.v t =
      (g (H₀.a j) - g (H₀.P.hit j))/U.rise (H₀.a j)*U.v t := by
  let g := Zv H₀ ε P f j
  have hd := interpolate_deriv (h.pair j).fst.toIncoming
    (g (H₀.P.hit j)) (g (H₀.a j)) t
  refine (uniqueDiffWithinAt_Iic t).eq_deriv _ (h.height_left j t) ?_
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
  filter_upwards [Icc_mem_nhdsLE_of_mem ht] with u hu using h.affine hu

theorem rate_post (ht : t ∈ Ioc (H₀.a j) (H₀.P.hit (j+1))) (hs : t ≤ s) :
    Zv H₀ ε P f j t + rate f t*(H₀.left j).h t = 0 := by
  have hz (u : ℝ) (hu : u ∈ post H₀ j) : Xv H₀ ε P f j u = 0 := by
    rw [Xv,horizontal,h.post_zero hu,mul_zero]
  have hd : HasDerivWithinAt (Xv H₀ ε P f j) 0 (Iic t) t := by
    refine (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
    filter_upwards [Icc_mem_nhdsLE_of_mem ht] with u hu using hz u hu
  have he := (uniqueDiffWithinAt_Iic t).eq_deriv _ (h.horizontal_left j hs) hd
  rw [hz t (Ioc_subset_Icc_self ht),mul_zero,sub_zero] at he
  exact (div_eq_zero_iff.mp he).resolve_right (mul_pos (by norm_num) h.relax).ne'

theorem post_rate_eq (ht : t ∈ Ioc (H₀.a j) (H₀.P.hit (j+1))) (hs : t ≤ s) :
    rate f t = -Zv H₀ ε P f j t / (H₀.left j).h t := by
  rw [eq_div_iff ((h.pair j).fst.h_pos (Ioc_subset_Icc_self ht)).ne']
  linarith only [h.rate_post ht hs]

end Track


end Gauge

end PastFlow

end Attract

end PeriodicFronts
