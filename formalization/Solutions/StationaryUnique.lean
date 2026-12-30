module
public import Solutions.LogMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness of the stationary anchor with its own moving observation measure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Stationary
variable {f g : Shape} {w : ℝ → ℝ} {s c : ℝ}

def rate (f : Shape) (y c s : ℝ) := B y * f.j s * (f.P s y-c)

theorem rate_cont (hf : f.Valid d) (hy : y ∈ levels) (c : ℝ) :
    ContinuousOn (rate f y c) band :=
  (continuousOn_const.mul hf.j_cont).mul ((hf.P_cont hy).sub continuousOn_const)

theorem rate_identity (hf : f.Valid d) (hy : y ∈ levels) (hb : s ∈ band) (c : ℝ) :
    rate f y c s = f.j s / f.vel s y - B y * c * f.j s := by
  have hp := B_pos (levels_open hy)
  have hv := hf.vel_pos hb hy
  unfold rate Shape.P Shape.vel
  unfold Shape.vel at hv
  field_simp

theorem rate_integral (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels) (c : ℝ) :
    (∫ s in band, w s * rate f y c s) = B y * (f.travel w * (f.mean w y-c)) := by
  have he (s : ℝ) : w s*rate f y c s =
      B y * (w s*f.j s*f.P s y - (w s*f.j s)*c) := by unfold rate; ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub (hf.mean_integrable hw hy)
    ((hf.travel_integrable hw).mul_const c),integral_mul_const,← hf.mean_mul hw,
    mul_sub (f.travel w)]
  rfl

theorem balance_cont (hf : f.Valid d) (hg : g.Valid d)
    (hy : y ∈ levels) (w : ℝ → ℝ) : ContinuousOn (balance f g w y) band := by
  have ha : ContinuousOn (fun s => f.vel s y) band := continuousOn_const.add hf.r_cont
  have hb : ContinuousOn (fun s => g.vel s y) band := continuousOn_const.add hg.r_cont
  exact ((ha.log (fun _ hs => (hf.vel_pos hs hy).ne')).sub
      (hb.log (fun _ hs => (hg.vel_pos hs hy).ne'))).sub
    (continuousOn_const.mul (ha.sub hb))

theorem balance_rate (hf : f.Valid d) (hg : g.Valid d) (hy : y ∈ levels)
    (w : ℝ → ℝ) (hb : s ∈ Ioo sLow sHigh) :
    HasDerivAt (balance f g w y)
      (rate f y (g.mean w 0) s - rate g y (g.mean w 0) s) s := by
  have hm : s ∈ band := Ioo_subset_Icc_self hb
  have ha : HasDerivAt (fun t => f.vel t y) (f.j s) s :=
    (hf.shift_rate hb).const_add (f.u y)
  have he : HasDerivAt (fun t => g.vel t y) (g.j s) s :=
    (hg.shift_rate hb).const_add (g.u y)
  refine (((ha.log (hf.vel_pos hm hy).ne').fun_sub (he.log (hg.vel_pos hm hy).ne')).fun_sub
    ((ha.fun_sub he).const_mul (g.mean w 0*B y))).congr_deriv ?_
  rw [rate_identity hf hy hm,rate_identity hg hy hm]
  ring

theorem ordered_unique (hf : Anchor d w f) (hg : Anchor d w g)
    (hs : floorS d < sLow) (hw : Speed w) (hc : g.mean w 0 ≤ f.mean w 0) :
    SameShape f g := by
  by_contra hne
  obtain ⟨y,hy⟩ := test_level hf hg hs hw hc hne
  obtain ⟨hl,hr,hu,hv⟩ := hy.comparisons hf hg hs hw hc
  have h₁ := rate_cont hf.valid hy.level (g.mean w 0)
  have h₂ := rate_cont hg.valid hy.level (g.mean w 0)
  have he := weighted_negative hw (balance_cont hf.valid hg.valid hy.level w)
    (h₁.sub h₂) (fun _ hb => balance_rate hf.valid hg.valid hy.level w hb) hl hr hu hv
  simp only [Pi.sub_apply,mul_sub (w _)] at he
  have hi₁ : IntegrableOn (fun s => w s * rate f y (g.mean w 0) s) band :=
    (hw.2.1.mul h₁).integrableOn_compact isCompact_Icc
  have hi₂ : IntegrableOn (fun s => w s * rate g y (g.mean w 0) s) band :=
    (hw.2.1.mul h₂).integrableOn_compact isCompact_Icc
  rw [integral_sub hi₁ hi₂,rate_integral hf.valid hw hy.level,
    rate_integral hg.valid hw hy.level,hf.constant hs hw hy.level,hg.constant hs hw hy.level,
    sub_self,mul_zero,mul_zero,sub_zero] at he
  exact (mul_nonneg (B_pos (levels_open hy.level)).le
    (mul_nonneg hf.2.1.le (sub_nonneg.mpr hc))).not_gt he

end Stationary

theorem Plan.Anchor.unique {w : ℝ → ℝ} {f g : Shape} (hf : Anchor d w f)
    (hs : floorS d < sLow) (hw : Speed w) (hg : Anchor d w g) : SameShape f g := by
  rcases le_total (g.mean w 0) (f.mean w 0) with hc|hc
  · exact Stationary.ordered_unique hf hg hs hw hc
  exact (Stationary.ordered_unique hg hf hs hw hc).symm

end PeriodicFronts
