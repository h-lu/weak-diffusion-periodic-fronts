module
public import Solutions.Mixing
public import Solutions.ActualReading
public import Solutions.Spatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted size for profiles with a bounded stretched density
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}

open Mix.Kato
variable {α : ℝ}

theorem wt_integral (ha : 0 < α) :
    IntegrableOn (wt (α-1)) levels ∧ (∫ x in levels, wt (α-1) x) = 1/α := by
  have he : ∀ x ∈ levels, HasDerivAt (fun y => -(wt α y)/α) (wt (α-1) x) x := by
    intro x hx
    refine ((wt_deriv α (levels_open hx)).neg.div_const α).congr_deriv ?_
    field_simp
  have ht := (wt_vanish ha).neg.div_const α
  rw [neg_zero,zero_div] at ht
  obtain ⟨hi,hm⟩ := integrate_level_deriv zero_level he (fun _ hx => (wt_pos _ hx).le) ht
  exact ⟨hi,by simpa [wt,levels,neg_div] using hm⟩

theorem size_upper (ha : 0 < α) (hc : ContinuousOn g openLevels)
    (hb : ∀ x ∈ levels, |B x * g x| ≤ M) :
    SizeFinite α g ∧ levelSize α g ≤ M * (1/α) + M := by
  have hsup : ∀ x ∈ levels, levelSup α g x ≤ M := fun x hx =>
    (mul_le_of_le_one_left (abs_nonneg _) (wt_le ha.le hx)).trans (hb x hx)
  have hm : M ∈ upperBounds (levelSup α g '' levels) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hsup x hx
  have he (x : ℝ) (hx : x ∈ levels) : wt α x * |g x| ≤ M * wt (α-1) x := by
    have hp : 1-x ≤ B x := by
      rw [Green.B_split]
      exact le_mul_of_one_le_right (sub_nonneg.mpr hx.2.le) (by linarith only [hx.1])
    have hh := hb x hx
    rw [abs_mul,abs_of_pos (B_pos (levels_open hx))] at hh
    rw [wt_sub α (levels_open hx),← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hx.2)]
    linarith only [mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hh) (wt_pos α hx).le]
  obtain ⟨hi,hu⟩ := wt_integral ha
  have hi' : IntegrableOn (fun x => wt α x*|g x|) levels := by
    apply (hi.const_mul M).mono'
      ((((wt_cont α).mul hc.abs).mono (show levels ⊆ openLevels from fun _ hx =>
        levels_open hx)).aestronglyMeasurable measurableSet_Ico)
    filter_upwards [ae_restrict_mem (show MeasurableSet levels from measurableSet_Ico)] with x hx
    change ‖wt α x * |g x|‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ hx).le (abs_nonneg _))]
    exact he x hx
  refine ⟨⟨hi',M,hm⟩,add_le_add ?_ (csSup_le ⟨_,mem_image_of_mem _ zero_level⟩ hm)⟩
  have he' := setIntegral_mono_on hi' (hi.const_mul M) measurableSet_Ico he
  rw [integral_const_mul,hu] at he'
  exact he'

theorem density_le (hg : Reading d k K g s r z) (hx : x ∈ levels) :
    |B x * g x| ≤ K := by
  have hp := (B_pos (levels_open hx)).le
  have hl := mul_nonneg hp hg.radius.1
  have hu := (mul_le_of_le_one_left hg.radius.1 (B_le_one x)).trans hg.radius.2
  rw [abs_le]
  constructor <;> linarith only [hl,hu,(hg.slope x hx).1,(hg.slope x hx).2,hg.pos]

theorem centered_sub (hg : Centered g) (hf : Centered f) :
    Centered (fun x => g x - f x) := by
  unfold Centered
  simp_rw [mul_sub]
  exact ⟨hg.1.sub hf.1,by rw [integral_sub hg.1 hf.1,hg.2,hf.2,sub_zero]⟩

theorem difference (ha : 0 < α) (hg : Reading d k K g s r z) (hs : RegularSlope g)
    (hf : Reading d k K f t u w) (ht : RegularSlope f) :
    Mix.Slice α (fun x => g x-f x) ∧
      levelSize α (fun x => g x-f x) ≤ 2*K*(1/α)+2*K := by
  have hc := hs.smooth.continuousOn.sub ht.smooth.continuousOn
  have h (x : ℝ) (hx : x ∈ levels) : |B x*(g x-f x)| ≤ 2*K := by
    rw [mul_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add (density_le hg hx) (density_le hf hx))
  obtain ⟨hi,hu⟩ := size_upper ha hc h
  exact ⟨⟨centered_sub (hg.centered_mass hs) (hf.centered_mass ht),hi,hc,
    fun _ hx => by rw [hs.even _ (levels_open hx),ht.even _ (levels_open hx)]⟩,hu⟩

end Passage

end PeriodicFronts
