module
public import Solutions.RadialDampingEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform divergence of the signed barrier residual to minus infinity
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

namespace Reference
variable (h : Reference d k M w f)
include h

theorem residual_edge :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∀ g m s, Site d k M w f g x m → s ∈ band →
      residual k f g w x m s ≤ buffer k M f w - f.mean w 0*k*distance x := by
  filter_upwards [h.edge,drift_edge (mul_pos h.cpos h.pos)] with x he hd g m s p hs
  have hx := distance_nonneg p.level
  have hp := mul_le_mul_of_nonneg_right (he g m s p hs)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.level.1) hx)
  have hh := mul_le_mul_of_nonneg_right hd hx
  have hl := lap_scaled p.inside
  rw [mul_div_right_comm] at hl
  unfold buffer
  linarith only [p.residual_bound hs,hp,hh,hl]

theorem edge_bound (hL : 0 < L) :
    ∃ b ∈ levels, ∀ x, b < x → ∀ g m, Site d k M w f g x m →
      ∀ s ∈ band, residual k f g w x m s ≤ -L * (B x * g.vel s x)^2 := by
  have hp := mul_pos h.cpos h.pos
  have he := h.residual_edge.and (distance_tendsto.eventually
    (eventually_ge_atTop ((buffer k M f w + L*M^2)/(f.mean w 0*k))))
  obtain ⟨a,ha,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  refine ⟨max 0 a,⟨le_max_left _ _,max_lt zero_lt_one ha⟩,?_⟩
  intro x hx g m p s hs
  obtain ⟨hh,hd⟩ := hb (show x ∈ Ioo a 1 from ⟨(le_max_right _ _).trans_lt hx,p.level.2⟩)
  have ht := (div_le_iff₀' hp).mp hd
  have hv := p.real_range hs
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.pos.le.trans hv.1) hv.2 2) hL.le
  linarith only [hh g m s p hs,ht,hm]

theorem global_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ x g m, Site d k M w f g x m →
      ∀ s ∈ band, residual k f g w x m s ≤ L * (B x * g.vel s x)^2 := by
  obtain ⟨b,hb,he⟩ := h.edge_bound zero_lt_one
  let L := (buffer k M f w + 8*distance b)/k^2
  have hL : 0 < L := div_pos (add_pos_of_pos_of_nonneg h.buffer_pos
    (mul_nonneg (by norm_num) (distance_nonneg hb))) (sq_pos_of_pos h.pos)
  refine ⟨L,hL,fun x g m p s hs => ?_⟩
  rcases le_or_gt x b with hx|hx
  · have hh : L*k^2 = buffer k M f w + 8*distance b :=
      div_mul_cancel₀ _ (sq_pos_of_pos h.pos).ne'
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.pos.le (p.real_range hs).1 2) hL.le
    linarith only [p.residual_top hs,distance_inc.monotoneOn p.level hb hx,hh,hm]
  exact (he _ hx _ _ p _ hs).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hL]) (sq_nonneg _))

end Reference

end Radial

end PeriodicFronts
