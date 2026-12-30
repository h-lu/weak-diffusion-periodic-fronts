module
public import Solutions.ZoomIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform stretched derivatives of all coefficients including the weighted source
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

namespace Zoom
open Interior
variable {ξ α β : ℝ} {p₁ p₂ : ℝ → ℝ} {D₁ : ℕ → ℝ}


open SpaceJet
variable {ι : Type*}

theorem warp_B (α ξ : ℝ) : warp α B ξ = Mix.power (α-1) (tanh ξ) := by
  rw [warp,Mix.power,Mix.power,show -(α-1) = -α+1 by ring,rpow_add (B_pos (stretch_mem ξ)),
    rpow_one]

theorem through_B (hα : α ≤ 1) (N : ℕ) : Through N (fun (_ : ι) => warp α B) := by
  induction N with
  | zero =>
    have hs : ContDiff ℝ ∞ (warp α B) :=
      ((Mix.power_smooth α).mul Mix.B_smooth).comp_contDiff stretch_smooth stretch_mem
    refine Through.start (fun _ => hs) (Growth.of_le one_pos ?_)
    intro i ξ
    rw [warp_B,abs_of_pos (Mix.power_pos _ (stretch_mem ξ))]
    simpa only [Mix.power,neg_zero,rpow_zero] using
      (Mix.power_mono (stretch_mem ξ) (sub_nonpos.mpr hα))
  | succ N ih =>
    refine ih.succ ?_
    rw [dx_succ']
    have he : dx 1 (fun (_ : ι) => warp α B) =
        (fun _ _ => 2*(α-1))*(fun _ => tanh)*(fun _ => warp α B) := by
      ext i ξ
      rw [dx_one,show warp α B = fun x => Mix.power (α-1) (tanh x) from funext (warp_B _),
        Mix.dx_tanh (Mix.power_smooth _),Mix.dx_power _ (stretch_mem ξ)]
      rfl
    rw [he]
    exact (((Through.const _ _).mul (tanh_family N)).mul ih).bound _ le_rfl

structure Slice (k K L : ℝ) where
  i : Stretched.Index k K
  a : ℝ
  b : ℝ
  c : ℝ
  ha : |a| ≤ L
  hb : |b| ≤ L
  hc : |c| ≤ L

def Slice.press (h : Slice k K L) := Stretched.pressureFamily h.i

theorem through_p (hk : 0 < k) (hK : 0 < K) (L : ℝ) (N : ℕ) :
    Through N (Slice.press (k := k) (K := K) (L := L)) := by
  have h := Stretched.pressure_bounds hk hK N
  refine ⟨fun i => h.smooth i.i,fun j hj => ?_⟩
  obtain ⟨C,hC,hh⟩ := h.bound j hj
  exact ⟨C,hC,fun i => hh i.i⟩

theorem through_source (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) (hα : α ≤ 1) (N : ℕ) :
    Through N (fun i : Slice k K L => source α i.press i.a i.b i.c) := by
  have hp := through_p hk hK L N
  have ha := Through.scalar (c := fun i : Slice k K L => i.a) hL (fun i => i.ha) N
  have hb := Through.scalar (c := fun i : Slice k K L => i.b) hL (fun i => i.hb) N
  have hc := Through.scalar (c := fun i : Slice k K L => i.c) hL (fun i => i.hc) N
  exact (through_B hα N).mul ((ha.add ((hb.mul (weight_family N)).mul (hp.mul hp))).add
    (hc.mul hp))


end Zoom

end PastFlow

end Attract

end PeriodicFronts
