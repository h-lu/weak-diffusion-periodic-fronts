module
public import Solutions.GridClear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Soundness of the finite checks at a distance slab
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

def Slab.meshOK (S : Slab) : Bool := decide (
  0 < S.steps ∧ 0 < S.height+S.diagonal ∧
  sum S.steps (interior S.hi (S.height+S.diagonal) S.scale S.cap S.rate) S.steps ≤ S.basic ∧
  sum S.steps (primitive S.scale S.rate) S.steps ≤ S.bill)

def Slab.accept (S : Slab) : Bool :=
  pressureOK S.lo S.scale S.power && S.ratesOK && S.outerOK &&
  S.clearOK S.basic 27 && S.clearOK (upMul S.height S.bill) 180 && S.meshOK

theorem mesh_ok (h : Limits d f w (val S.hi) (val S.height) (val S.scale) (val S.cap) (val S.rate))
    (hm : S.meshOK = true) :
    Block d f w (val S.height) 0 1 (val S.basic) (val S.bill) := by
  unfold Slab.meshOK at hm
  obtain ⟨hn,hp,ha,hb⟩ := of_decide_eq_true hm
  have ht := partial_sum h hp hn S.steps
  rw [node_end,one] at ht
  exact block_relax ht (nn _) (mono ha) (mono hb)

theorem accepted (hs : Recur.Peak d w G) (hx : distance ((G 0).z sLow) ∈ Icc (val S.lo) (val S.hi))
    (hc : S.accept = true) : False := by
  simp only [Slab.accept,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hp,hr⟩,ho⟩,h₁⟩,h₂⟩,hm⟩ := hc
  obtain ⟨he,hρ,hv,ht⟩ := outer_ok ho
  have hx' := he.le.trans hx.1
  have hz := of_peak hs ((le_add_of_nonneg_right (nn _)).trans hx')
  have hh := slab_limits hz hx hp hr
  have hl := (rates_ok hr).2.2.1
  refine HighZone.exclude hs hh (nn _) hl (nn _) hx' hρ hv (nn _) ht (mesh_ok hh hm) (nn _) ?_ ?_
  · exact (by simpa only [Nat.cast_ofNat] using clear_ok h₁ le_rfl)
  have hk := clear_ok h₂ (hi_mul _ _)
  rw [show (↑(180:ℕ):ℝ)/100 = 9/5 by norm_num] at hk
  exact hk

end Grid

end PeriodicFronts
