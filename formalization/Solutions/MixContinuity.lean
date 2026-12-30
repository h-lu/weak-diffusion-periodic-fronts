module
public import Solutions.MixFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity up to the clock cuts and integration of the time derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {S : Set ℝ} {D : ST}

theorem anchored_joint (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (fun p : ℝ × ℝ => anchored (G p.1) p.2) (S ×ˢ openLevels) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  let L := 𝓝[S ×ˢ openLevels] (t,x)
  have hi : Tendsto (fun p : ℝ × ℝ => p) L (𝓝 (t,x)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ p : ℝ × ℝ in L, p.1 ∈ S :=
    (eventually_mem_nhdsWithin).mono fun _ hp => hp.1
  refine moving_primitive (u := fun p : ℝ × ℝ => G p.1) hx (continuousAt_snd.tendsto.comp hi)
    (Radial.section_cont hc ht) (hs.mono fun _ hp => Radial.section_cont hc hp) ?_
  intro y hy
  refine (hc (t,y) ⟨ht,hy⟩).tendsto.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_fst.tendsto.comp hi).comp tendsto_fst).prodMk_nhds tendsto_snd,?_⟩
  exact (tendsto_fst.eventually hs).and (tendsto_snd.eventually (isOpen_Ioo.eventually_mem hy))

theorem potential_joint (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (fun p : ℝ × ℝ => shapePotential (G p.1) p.2) (S ×ˢ openLevels) :=
  (anchored_joint (G := fun t => anchored (G t)) (anchored_joint hc)).mul
    (continuousOn_const.div (B_cont.comp continuous_snd).continuousOn
      fun _ hp => (B_pos hp.2).ne')

theorem density_joint (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels)) :
    ContinuousOn (fun p : ℝ × ℝ => density (G p.1) p.2) (S ×ˢ openLevels) :=
  (B_cont.comp continuous_snd).continuousOn.mul hc

theorem anchored_time (hs : IsOpen S) (hc : ContinuousOn (Function.uncurry G) (S ×ˢ openLevels))
    (hd : ContinuousOn (Function.uncurry D) (S ×ˢ openLevels))
    (he : ∀ t ∈ S, ∀ x ∈ levels, HasDerivAt (fun s => G s x) (D t x) t)
    (ht : t ∈ S) (hx : x ∈ levels) :
    HasDerivAt (fun s => anchored (G s) x) (anchored (D t) x) t := by
  have hi := level_between zero_level hx
  have hh : Icc 0 x ⊆ openLevels := fun _ hy => levels_open (hi hy)
  have hv := Radial.average_deriv (F := G) (D := D) hs isCompact_Icc ht
    (fun _ hu => (Radial.section_cont hc hu).mono hh) (hd.mono (prod_mono Subset.rfl hh))
      (fun u hu y hy => he u hu y (hi hy))
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1] at hv
  exact hv

end Mix

end PeriodicFronts
