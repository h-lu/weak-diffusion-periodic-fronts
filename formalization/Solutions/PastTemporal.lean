module
public import Solutions.PastQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Temporal equicontinuity of the first two spatial derivatives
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

variable {α : Type*} {L₀ : Filter α} {I : α → ℕ} {T₀ X₀ : α → ℝ}
  {U₀ : ℕ → Vector} {V₀ : Vector} {J : Set ℝ}

theorem Vector.Control.space_h (h : V₀.Control C J) (ht : t ∈ J) (x y : ℝ) :
    |V₀.h t x-V₀.h t y| ≤ C*|x-y| :=
  slope_bound (h.second t ht) (h.size t ht).second y x

theorem Vector.Control.space_G (h : V₀.Control C J) (ht : t ∈ J) (x y : ℝ) :
    |V₀.G t x-V₀.G t y| ≤ C*|x-y| :=
  slope_bound (h.first t ht) (h.size t ht).first y x

theorem Controlled.local_control (h : Controlled U₀)
    (hi : Tendsto I L₀ horizon) (ht : Tendsto T₀ L₀ (𝓝 t)) :
    ∃ C > (0:ℝ), ∀ᶠ z in L₀, (U₀ (I z)).Control C (Icc (t-1) (t+1)) ∧
      T₀ z ∈ Icc (t-1) (t+1) := by
  obtain ⟨C,hc⟩ := h t
  obtain ⟨_,hu⟩ := hc.exists
  exact ⟨C,hu.pos,(hi.eventually hc).and (ht.eventually
    (Icc_mem_nhds (by linarith) (by linarith)))⟩

theorem Controlled.time_mass (h : Controlled U₀)
    (hi : Tendsto I L₀ horizon) (ht : Tendsto T₀ L₀ (𝓝 t)) (x : ℝ) :
    Tendsto (fun z => (U₀ (I z)).G (T₀ z) x - (U₀ (I z)).G t x) L₀ (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.local_control hi ht
  have hh := (ht.sub_const t).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [hc] with z hz
  rw [Real.dist_eq,sub_zero]
  exact hz.1.mass _ hz.2 t ⟨by linarith,by linarith⟩ _

theorem Controlled.time_first (h : Controlled U₀)
    (hi : Tendsto I L₀ horizon) (ht : Tendsto T₀ L₀ (𝓝 t)) (x : ℝ) :
    Tendsto (fun z => (U₀ (I z)).h (T₀ z) x - (U₀ (I z)).h t x) L₀ (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h.local_control hi ht
  have hx : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
  refine derivative_zero (f₀ := fun z x => (U₀ (I z)).G (T₀ z) x - (U₀ (I z)).G t x)
    (g₀ := fun z x => (U₀ (I z)).h (T₀ z) x - (U₀ (I z)).h t x)
    (w₀ := fun r => 2*(C*r)) ?_ ?_ ?_ ?_ (h.time_mass hi ht) x
  · exact hc.mono fun _ hz y => (hz.1.first _ hz.2 y).sub (hz.1.first _ hx y)
  · intro u _ v _ huv
    dsimp only
    gcongr
  · have he : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using! (he.const_mul C).const_mul 2
  · exact hc.mono fun _ hz => sub_modulus (w₀ := fun r => C*r)
      (hz.1.space_h hz.2) (hz.1.space_h hx)

end PastFlow

end Attract

end PeriodicFronts
