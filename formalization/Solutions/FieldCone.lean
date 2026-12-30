module
public import Solutions.ConePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary graph inequality for pairs of physically trapped trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {a b : ℝ} {Q P : ℝ → D d} {u v : ST}

def low (Q : ℝ → D d) (a : ℝ) := ∀ t ∈ Ici a, |field (Q t)| ≤ 1/10

def weight (Q P : ℝ → D d) :=
  peakFn (fun t => field (Q t) - field (P t))

theorem peak_gap (hu : HasProfile ε Q u) (hv : HasProfile ε P v)
    (hf : FollowsField η Q) (hg : FollowsField η P)
    (hε : 0 < ε) (hη : 0 < η) (hsmall : η ≤ 1/1120)
    (ha : 0 < a) (hab : a ≤ b) (hl : low Q a) (hr : low P a)
    (hm : ∀ t ∈ Ici a, |weight Q P t| ≤ |weight Q P b|)
    (hp : 0 < field (Q b)-field (P b)) :
    |field (Q a) - field (P a)| ≤ 8*gap (Q a) (P a) := by
  have hb := ha.trans_le hab
  let f := fun t => field (Q t) - field (P t)
  have hk (t : ℝ) (ht : t ∈ Ici a) : |f t| ≤ f b * exp (112*(t-b)) := by
    have he := peak_bound (f := f) (hm t ht)
    rwa [abs_of_pos (show 0 < f b from hp)] at he
  have hs := response hu hv hε ha hab hp.le (fun t ht => hk t ht.1)
  have hd := peak_sign (f := f) hab hm hp ((hf b hb).sub (hg b hb))
  have he : feedback (Q b) - feedback (P b) ≤ 112*(field (Q b)-field (P b))*η := by
    rw [← sub_div] at hd
    exact (div_le_iff₀ hη).mp hd
  unfold feedback beta at he
  have h₁ : field (Q b) - field (P b) ≤ 8*gap (Q a) (P a) := by
    linarith only [he,(abs_le.mp hs).2,cubic (hl b hab) (hr b hab) hp,
      mul_le_mul_of_nonneg_left hsmall hp.le]
  exact (hk a le_rfl).trans ((mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hab)))).trans h₁)

/-- Works at any strictly positive entry time. Spatial or temporal monotonicity
of either solution is unnecessary. -/
theorem graph (hu : HasProfile ε Q u) (hv : HasProfile ε P v)
    (hf : FollowsField η Q) (hg : FollowsField η P)
    (hε : 0 < ε) (hη : 0 < η) (hsmall : η ≤ 1/1120)
    (ha : 0 < a) (hl : low Q a) (hr : low P a) :
    |field (Q a) - field (P a)| ≤ 8*gap (Q a) (P a) := by
  let f := fun t => field (Q t) - field (P t)
  rcases eq_or_lt_of_le (abs_nonneg (f a)) with hz|hz
  · exact hz.ge.trans (mul_nonneg (by norm_num) dist_nonneg)
  have hc : ContinuousOn f (Ici a) := by
    intro t ht
    have ht' := ha.trans_le ht
    exact ((hf t ht').sub (hg t ht')).continuousAt.continuousWithinAt
  have hb (t : ℝ) (ht : t ∈ Ici a) : |f t| ≤ 1/10 + 1/10 :=
    (abs_sub _ _).trans (add_le_add (hl t ht) (hr t ht))
  obtain ⟨b,hab,hm⟩ := peak_exists hc hb hz
  have hp : 0 < |f b| := by
    apply lt_of_lt_of_le hz
    exact (peak_bound (hm a le_rfl)).trans (mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hab))))
  rcases lt_or_gt_of_ne (abs_pos.mp hp) with hs|hs
  · have hn (t : ℝ) : |weight P Q t| = |peakFn f t| := by
      unfold weight peakFn f
      rw [abs_mul,abs_mul,abs_sub_comm]
    have hm' : ∀ t ∈ Ici a, |weight P Q t| ≤ |weight P Q b| := by
      intro t ht
      rw [hn,hn]
      exact hm t ht
    have hh : 0 < field (P b)-field (Q b) := sub_pos.mpr (sub_neg.mp hs)
    rw [abs_sub_comm,gap,dist_comm]
    exact peak_gap hv hu hg hf hε hη hsmall ha hab hr hl hm' hh
  exact peak_gap hu hv hf hg hε hη hsmall ha hab hl hr hm hs

theorem physical (hε : 0 < ε) (hη : 0 < η) (hsmall : η ≤ 1/1120)
    (ha : 0 < a) (p q : D d)
    (hp : low (evolveD hε hη p) a) (hq : low (evolveD hε hη q) a) :
    |field (evolveD hε hη p a) - field (evolveD hε hη q a)| ≤
      8 * gap (evolveD hε hη p a) (evolveD hε hη q a) :=
  graph (evolveN_hasProfile hε hη p) (evolveN_hasProfile hε hη q)
    (fun _ ht => evolveD_field_deriv hε hη p ht)
    (fun _ ht => evolveD_field_deriv hε hη q ht) hε hη hsmall ha hp hq

end FieldCone
end PeriodicFronts
