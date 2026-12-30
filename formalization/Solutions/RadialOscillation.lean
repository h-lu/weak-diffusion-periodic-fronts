module
public import Solutions.RadialStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing radial oscillation for every realized trajectory in the far range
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

theorem small_product (C : ℝ) (ha : 0 < a) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*C < a := by
  have ht : Tendsto (fun δ : ℝ => δ*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id'.tendsto (0:ℝ)) (s := Ioi (0:ℝ))).mul_const C
  exact ht.eventually (gt_mem_nhds ha)

namespace Reference
variable (h : Reference d k M w f)
include h

theorem no_pair (hη : 0 < η) (h₁ : η ≤ 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (g : Shape) (x y : ℝ), Readout d k M g →
      Peak δ g f x → Peak δ f g y → 0 ≤ radialRate g w x - radialRate g w y + δ →
      below δ g f x + below δ f g y < 2*η := by
  obtain ⟨C,hC,b,hb,hl⟩ := h.localize
  obtain ⟨A,hA,ha⟩ := h.separated hb hη h₁
  filter_upwards [small_product C hA,small_product (1+allowance k) (half_pos h.pos),
    self_mem_nhdsWithin] with δ hd hs hδ g x y hg px py ht
  change 0 < δ at hδ
  obtain ⟨m,hm⟩ := px.slide hg h.read hδ
  obtain ⟨l,hh⟩ := py.slide h.read hg hδ
  have p := hm.forward h hg hδ
  have q := hh.backward h hg hδ hs.le
  have hh' : Slide k M δ f g y (- -l) := by rwa [neg_neg]
  obtain ⟨hx,hy,hu⟩ := hl _ _ _ _ _ _ p q hm hh' hδ ht
  by_contra! he
  have hv := ha _ _ _ _ _ _ p q hm hh' hx hy he
  linarith only [hv,hu,hd]

variable {A : Sample d} {W : Window}
variable (hs : SampleLimit A W a b G) (hr : ∀ t, Readout d k M (G t))
include hs hr

theorem order (T : ℝ) (hx : x ∈ levels) (hy : y ∈ levels) :
    radial (G T) x - radial f x ≤ radial (G T) y - radial f y := by
  by_contra! hu
  let D := (radial (G T) x - radial f x) - (radial (G T) y - radial f y)
  have hd : 0 < D := sub_pos.mpr hu
  let η := min (D/4) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have h₁ : η ≤ 1 := min_le_right _ _
  have h₂ : η ≤ D/4 := min_le_left _ _
  obtain ⟨δ,hp,hδ,hc⟩ := ((h.no_pair hη h₁).and
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (small_product (wall x+wall y) (half_pos hd)))).exists
  have he : 2*η ≤ score G f δ T (T,x,y) := by
    dsimp only [score,below]
    unfold D at h₂ hc
    linarith only [h₂,hc]
  obtain ⟨t,p,q,hx',hy',hh,ht⟩ := attain hs h.base.low h.speed hr h.read hδ hx hy T
    ((by positivity : 0 < 2*η).trans_le he)
  exact (hp _ _ _ (hr t) hx' hy' ht).not_ge (he.trans hh)

theorem constant (T : ℝ) : SameShape (G T) f := by
  apply constant_same (m := radial (G T) 0 - radial f 0) (hr T) h.read
  exact fun _ hx => le_antisymm (h.order hs hr T hx zero_level)
    (h.order hs hr T zero_level hx)

end Reference

end Radial

end PeriodicFronts
