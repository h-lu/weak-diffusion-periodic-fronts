module
public import Solutions.RadialDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strict inward drift close to the open end
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

theorem Reference.edge (h : Reference d k M w f) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∀ g m s, Site d k M w f g x m → s ∈ band →
      2+f.mean w 0*k ≤ damping f g w x m s := by
  let c := f.mean w 0
  let H := clearance k M
  have hl : ContinuousAt (fun y => (2+c*k)*(1+B y*H/k)^2) 1 :=
    continuousAt_const.mul ((continuousAt_const.add
      ((B_cont.continuousAt.mul continuousAt_const).div_const _)).pow _)
  have hr : ContinuousAt (fun y => 2*(c*k+1-c*B y*H)) 1 :=
    continuousAt_const.mul (continuousAt_const.sub
      ((continuousAt_const.mul B_cont.continuousAt).mul continuousAt_const))
  have hp := mul_pos h.cpos h.pos
  have he := hl.eventually_lt hr (by
    simp only [B,c,one_pow,sub_self,mul_zero,zero_mul,zero_div,add_zero,sub_zero,mul_one]
    linarith only [hp])
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx g m s p hs
  have hd := mul_pos (second_pos h.valid h.speed p.level)
    (sq_pos_of_pos (mul_pos p.bpos (p.pos hs)))
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left (p.denom_bound hs)
    (show 0 ≤ 2+f.mean w 0*k by linarith only [hp])).trans (hx.le.trans (p.numer_bound hs))

theorem drift_edge (hη : 0 < η) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, 4/x - (2+η)*(2*x) ≤ -η := by
  have hc : ContinuousAt (fun x : ℝ => 4/x - (2+η)*(2*x)) 1 :=
    (continuousAt_const.div (continuousAt_id' (1:ℝ)) one_ne_zero).sub
      (continuousAt_const.mul (continuousAt_const.mul (continuousAt_id' (1:ℝ))))
  have ht := hc.eventually_lt (continuousAt_const (y := -η)) (by
    rw [div_one]
    linarith)
  exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hx => hx.le

def buffer (k M : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  10 + dampingCap k M f w * (1+allowance k)

def residual (k : ℝ) (f g : Shape) (w : ℝ → ℝ) (x m s : ℝ) :=
  B x^2 * lap x - damping f g w x m s * (B x * push k x)

theorem Reference.buffer_pos (h : Reference d k M w f) : 0 < buffer k M f w := by
  have hp := h.damping_pos
  have ha := zero_lt_one.trans_le (allowance_one h.pos)
  unfold buffer
  positivity

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem residual_bound (hs : s ∈ band) :
    residual k f g w x m s ≤ B x^2*lap x - damping f g w x m s*(2*x*distance x) +
      dampingCap k M f w * (1+allowance k) := by
  have hb := p.damping_bounds hs
  have hu := mul_le_mul_of_nonneg_left (push_scaled p.ref.pos p.level) hb.1.le
  have hv := mul_le_mul_of_nonneg_right hb.2
    (show 0 ≤ 1+allowance k by linarith only [allowance_one p.ref.pos])
  unfold residual
  linarith only [hu,hv]

theorem residual_top (hs : s ∈ band) :
    residual k f g w x m s ≤ buffer k M f w + 8*distance x := by
  have hp := mul_nonneg (p.damping_bounds hs).1.le
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.level.1) (distance_nonneg p.level))
  unfold buffer
  linarith only [p.residual_bound hs,lap_top p.inside,hp]

end Site

end Radial

end PeriodicFronts
