module
public import Solutions.EndExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A nonempty interval of near rigidity at the open end
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def gapCut : ℝ := (1/exp (2*cutoff))^2/4

theorem gapCut_mem : gapCut ∈ Ioc (0:ℝ) (1/2) := by
  have hh : 1 ≤ exp (2*cutoff) := Real.one_le_exp_iff.mpr (by linarith only [cutoff_large])
  have he := pow_le_one₀ (by positivity : 0 ≤ 1/exp (2*cutoff))
    ((div_le_one (exp_pos _)).mpr hh) (n := 2)
  unfold gapCut
  exact ⟨by positivity,by linarith only [he]⟩

theorem length_lower (hz : z ∈ levels) (hx : distance z < cutoff) :
    1/exp (2*cutoff) < 1-z := by
  have h := mul_lt_mul_of_pos_right
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx two_pos)) (sub_pos.mpr hz.2)
  rw [exponential hz] at h
  rw [div_lt_iff₀ (exp_pos _),mul_comm]
  linarith only [h,hz.1]

theorem compact_distance (hp : Recur.Peak d w G) :
    distance ((G 0).z sLow) < cutoff := by
  rcases le_or_gt (gap d) (1/2) with hg|hg
  · exact peak_distance hp hg
  have hf := hp.occurs.1 0
  have hz := hf.level low_band
  have he := gap_le hf hp.speed (fun _ => floor hp.near hp.speed hp.occurs 0)
  have hr : 1/20 ≤ 1-(G 0).z sLow := by linarith only [he,hg]
  have hh := mul_le_mul_of_nonneg_left hr (exp_pos (2*distance ((G 0).z sLow))).le
  rw [exponential hz] at hh
  linarith only [hh,add_one_le_exp (2*distance ((G 0).z sLow)),hz.2,cutoff_large]

theorem compact_gap (hp : Recur.Peak d w G) : gapCut < gap d := by
  rcases le_or_gt (gap d) (1/2) with hg|hg
  · have hf := hp.occurs.1 0
    have hl := length_lower (hf.level low_band) (peak_distance hp hg)
    rw [gapCut,div_lt_iff₀ (by norm_num)]
    linarith only [pow_lt_pow_left₀ hl (by positivity) (by decide : 2 ≠ 0),
      gap_lower hp.near hf hg]
  exact gapCut_mem.2.trans_lt hg

theorem no_peak_small (hg : gap d ≤ gapCut) : ¬Recur.Peak d w G :=
  fun hp => (compact_gap hp).not_ge hg

theorem rigidity_small (hn : Near d) (hg : gap d ≤ gapCut) (hw : Speed w)
    (hf : Anchor d w f) : RigidLimit d w f :=
  (Recur.rigid_iff_no_peak hn hw hf).mpr fun _ => no_peak_small hg

theorem reduce_to_remaining
    (h : ∀ d w (G : ℝ → Shape), gap d ∈ Ioc gapCut (5/3) →
      distance ((G 0).z sLow) < cutoff → ¬Recur.Peak d w G) :
    Classification ∧ Stability :=
  Recur.reduce_to_peaks fun _ _ _ hp =>
    h _ _ _ ⟨compact_gap hp,hp.near.2⟩ (compact_distance hp) hp

end EndGap

end PeriodicFronts
