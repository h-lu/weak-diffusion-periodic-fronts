module
public import Solutions.PastTemporal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous convergence at variable times and positions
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

theorem Controlled.time_second (h : Controlled U₀)
    (hi : Tendsto I L₀ horizon) (ht : Tendsto T₀ L₀ (𝓝 t)) (x : ℝ) :
    Tendsto (fun z => (U₀ (I z)).k (T₀ z) x - (U₀ (I z)).k t x) L₀ (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h.local_control hi ht
  have hx : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
  refine derivative_zero (f₀ := fun z x => (U₀ (I z)).h (T₀ z) x - (U₀ (I z)).h t x)
    (g₀ := fun z x => (U₀ (I z)).k (T₀ z) x - (U₀ (I z)).k t x)
    (w₀ := fun r => 2*(C*√r)) ?_ ?_ ?_ ?_ (h.time_first hi ht) x
  · exact hc.mono fun _ hz y => (hz.1.second _ hz.2 y).sub (hz.1.second _ hx y)
  · intro u _ v _ huv
    dsimp only
    gcongr
  · have he : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sqrt_zero,mul_zero] using! (he.sqrt.const_mul C).const_mul 2
  · exact hc.mono fun _ hz => sub_modulus (w₀ := fun r => C*√r)
      (hz.1.size _ hz.2).holder (hz.1.size _ hx).holder

theorem Controlled.field_along (h : Controlled U₀) (hi : Tendsto I L₀ horizon)
    (ht : Tendsto T₀ L₀ (𝓝 t)) :
    Tendsto (fun z => (U₀ (I z)).e (T₀ z)) L₀ (𝓝 ((Vector.limit U₀).e t)) := by
  obtain ⟨C,_,hc⟩ := h.local_control hi ht
  have hh := (ht.sub_const t).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at hh
  exact conv_near ((h.field t).comp hi) hh (hc.mono fun _ hz =>
    hz.1.field _ hz.2 _ ⟨by linarith,by linarith⟩)

theorem Controlled.mass_along (h : Controlled U₀) (hi : Tendsto I L₀ horizon)
    (ht : Tendsto T₀ L₀ (𝓝 t)) (hx : Tendsto X₀ L₀ (𝓝 x)) :
    Tendsto (fun z => (U₀ (I z)).G (T₀ z) (X₀ z)) L₀ (𝓝 ((Vector.limit U₀).G t x)) := by
  have hg := (h.time_mass hi ht x).add ((h.mass t x).comp hi)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hg
  obtain ⟨C,_,hc⟩ := h.local_control hi ht
  have hh := (hx.sub_const x).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at hh
  exact conv_near hg hh (hc.mono fun _ hz => hz.1.space_G hz.2 _ _)

theorem Controlled.first_along (h : Controlled U₀) (hi : Tendsto I L₀ horizon)
    (ht : Tendsto T₀ L₀ (𝓝 t)) (hx : Tendsto X₀ L₀ (𝓝 x)) :
    Tendsto (fun z => (U₀ (I z)).h (T₀ z) (X₀ z)) L₀ (𝓝 ((Vector.limit U₀).h t x)) := by
  have hg := (h.time_first hi ht x).add ((h.first t x).comp hi)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hg
  obtain ⟨C,_,hc⟩ := h.local_control hi ht
  have hh := (hx.sub_const x).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at hh
  exact conv_near hg hh (hc.mono fun _ hz => hz.1.space_h hz.2 _ _)

theorem Controlled.second_along (h : Controlled U₀) (hi : Tendsto I L₀ horizon)
    (ht : Tendsto T₀ L₀ (𝓝 t)) (hx : Tendsto X₀ L₀ (𝓝 x)) :
    Tendsto (fun z => (U₀ (I z)).k (T₀ z) (X₀ z)) L₀ (𝓝 ((Vector.limit U₀).k t x)) := by
  have hg := (h.time_second hi ht x).add ((h.second t x).comp hi)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hg
  obtain ⟨C,_,hc⟩ := h.local_control hi ht
  have hh := (hx.sub_const x).abs.sqrt.const_mul C
  rw [sub_self,abs_zero,sqrt_zero,mul_zero] at hh
  exact conv_near hg hh (hc.mono fun _ hz => (hz.1.size _ hz.2).holder _ _)


end PastFlow

end Attract

end PeriodicFronts
