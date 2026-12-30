module
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# First-return subsequences, with one approximation valid on the entire orbit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M : ℝ} {w : ℝ → ℝ}
  {u v T : ℕ → ℝ} {Φ : ℕ → ℝ → X d} {f g : Shape} {δ b : ℝ}

/-- Each phase uses an actual inverse of the physical profile at that phase.
The inverse is chosen before the universal level quantifier. -/
def PhaseClose (Y : ℝ → X d) (f : Shape) (b δ : ℝ) : Prop :=
  ∀ t : ℝ, ∃ Q, InverseAt (Y t) Q ∧
    ∀ y ∈ Icc (0 : ℝ) b, |potential Q y - f.M y| < δ

theorem PhaseClose.congr (h : PhaseClose Y f b δ) (hb : b ∈ levels) (he : SameShape f g) :
    PhaseClose Y g b δ := by
  intro t
  obtain ⟨Q,hq,hh⟩ := h t
  refine ⟨Q,hq,fun y hy => ?_⟩
  rw [← he.1 (show y ∈ levels from ⟨hy.1,hy.2.trans_lt hb.2⟩)]
  exact hh y hy

theorem Plan.Tracks.all_phases (h : Tracks A (fun _ => f)) (hl : A.Legal W)
    (hr : ∀ i, FirstReturn W (A.ε i) (A.η i) (A.Y i) (T i))
    (hb : b ∈ levels) (hd : 0 < δ) :
    ∀ᶠ i in atTop, PhaseClose (A.Y i) f b δ := by
  have hh := hl.1.2.1.mul_const (2*W.long)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    h 0 1 zero_lt_one b hb δ hd] with i hi hi' t
  obtain ⟨a,ha,he⟩ := (hr i).2.2.1.2.1.exists_mem_Ico (hr i).bound.1 t (A.origin i)
  have ht : A.diffusionTime i a ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0)
      (mul_nonneg (hl.1.1 i).1.le (sub_nonneg.mpr ha.1)),?_⟩
    exact (mul_le_mul_of_nonneg_left (show a - A.origin i ≤ 2 * W.long from
      by linarith only [ha.2,(hr i).bound.2]) (hl.1.1 i).1.le).trans (le_of_lt hi)
  refine ⟨A.Q i a,?_,fun y hy => ?_⟩
  · rw [he]
    exact ((hl.2 i).2.2.2 a).1
  have hj := hi' _ ht y hy
  simpa only [iteratedDeriv_zero,hl.potential_at i a (show y ∈ levels from
    ⟨hy.1,hy.2.trans_lt hb.2⟩)] using hj

/-- Retain the limit of the periods and the uniform approximation by the *same*
stationary shape. No restrictions on the relative speed of the parameters. -/
theorem first_return_subsequence (hs : floorS d < sLow) (hw : Speed w) (ha : Approach u v)
    (hr : ∀ i, FirstReturn W (u i) (v i) (Φ i) (T i)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ f, Anchor d w f ∧
      Tendsto (T ∘ i) atTop (𝓝 (f.travel w)) ∧
      ∀ b ∈ levels, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, PhaseClose (Φ (i j)) f b δ := by
  obtain ⟨o,a,Q,z,hl,ht⟩ := sample_first_returns ha hr
  obtain ⟨i,hi,k,M,G,hg⟩ := hl.compact_readout hs
  refine ⟨i,hi,G 0,hg.anchor (T := T ∘ i) (fun j => hr (i j)) hs hw,?_,?_⟩
  · have he := (ht.reindex hi.tendsto_atTop).duration hg hs hw
    simpa only [Function.comp_def,add_sub_cancel_left] using he
  intro b hb δ hd
  exact (hg.tracks.congr (H := fun _ => G 0)
    fun t => (hg.constant (T := T ∘ i) (fun j => hr (i j)) t).1).all_phases
      hg.legal (T := T ∘ i) (fun j => hr (i j)) hb hd

/-- Upgrade a unique stationary limit to a rectangle uniform over all actual
first returns. Distinct windows may be used for the anchor and the returns. -/
theorem first_period_of_unique (hs : floorS d < sLow) (hw : Speed w)
    (hu : ∀ g, Anchor d w g → SameShape g f) (W : Window)
    (hd : 0 < δ) (hb : b ∈ levels) :
    Small fun ε η => ∀ Φ : ℝ → X d, ∀ T : ℝ, FirstReturn W ε η Φ T →
      |T-f.travel w| < δ ∧ PhaseClose Φ f b δ := by
  apply small_of_no_bad_sequence
  intro u v ha hn
  simp only [not_forall,Classical.not_imp] at hn
  choose Φ T hr hn' using hn
  obtain ⟨i,_,g,hg,ht,hc⟩ := first_return_subsequence hs hw ha hr
  have he := hu g hg
  rw [he.duration] at ht
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp ht δ hd).and (hc b hb δ hd)).exists
  exact hn' (i j) ⟨by simpa only [Real.dist_eq, Function.comp_apply] using hj,
    hj'.congr hb he⟩

end PeriodicFronts
