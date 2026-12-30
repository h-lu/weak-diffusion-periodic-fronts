module
public import Solutions.ClockStationary
public import Solutions.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# All alternating trajectories on the same small-parameter rectangle
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d δ b x : ℝ} {w : ℝ → ℝ} {f : Shape} {W : Window}
  {A : Sample d}

/-- A legal sample need not be periodic, and its origin is free. -/
theorem Plan.RigidLimit.tracks (h : RigidLimit d w f) (hs : floorS d < sLow)
    (ha : A.Legal W) : Tracks A (fun _ => f) := by
  intro k a ha' b hb δ hd
  by_contra hn
  obtain ⟨i,hi,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨j,hj,G,hG,ht⟩ := averaging_compact d hs W _ (ha.along hi)
  have ho : Occurs d G := ⟨hG,W,_,(ha.along hi).along hj,ht⟩
  have ht' : Tracks ((A.along i).along j) (fun _ => f) :=
    ht.congr fun t => (h.1 G ho t).1
  obtain ⟨n,hn⟩ := (ht' k a ha' b hb δ hd).exists
  exact hbad (j n) hn

/-- The time and the whole trajectory are chosen after the smallness
rectangle. Level derivatives are those of the even potential. -/
theorem Plan.RigidLimit.alternating_jets (h : RigidLimit d w f) (hs : floorS d < sLow)
    (W : Window) (n : ℕ) (hb : b ∈ levels) (hd : 0 < δ) :
    Small fun ε η => ∀ Y : ℝ → X d, Alternating W ε η Y →
      ∀ Q z, InverseFlow ε Y Q z → ∀ t : ℝ, ∀ y ∈ Icc 0 b,
        |iteratedDeriv n (fun x => potential (Q t) |x|) y - iteratedDeriv n f.M y| < δ := by
  apply small_of_no_bad_sequence
  intro u v ha hn
  simp only [not_forall] at hn
  choose Y hy Q z hq t y hl hn' using hn
  let A : Sample d := ⟨u,v,t,Y,Q,z⟩
  have hh : A.Legal W := ⟨ha,fun i => ⟨hy i,hq i⟩⟩
  obtain ⟨i,hi⟩ := (h.tracks hs hh n 1 zero_lt_one b hb δ hd).exists
  have he := hi 0 (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1) _ (hl i)
  have hM : A.M i 0 = fun x => potential (Q i (t i)) |x| := by
    funext x
    simp only [A,Sample.M,zero_div,add_zero]
  rw [hM] at he
  exact hn' i he

/-- Passage times and the integrated inverse slopes approach the same
stationary values on every physical turn. -/
theorem Plan.RigidLimit.alternating_turns (h : RigidLimit d w f) (hs : floorS d < sLow)
    (hw : Speed w) (hf : Anchor d w f) (W : Window) (hx : x ∈ levels) (hd : 0 < δ) :
    Small fun ε η => ∀ Y : ℝ → X d, Alternating W ε η Y →
      ∀ Q z, InverseFlow ε Y Q z → ∀ a b c, Turn W ε η Y a b c →
        |c-a-f.travel w| < δ ∧
        |(∫ t in Icc a c, inverseSlope Q t x / B x) - f.travel w * f.mean w x| < δ := by
  apply small_of_no_bad_sequence
  intro u v ha hn
  simp only [not_forall] at hn
  choose Y hy Q z hq a b c ht hn' using hn
  let A : Sample d := ⟨u,v,a,Y,Q,z⟩
  have hh : A.Legal W := ⟨ha,fun i => ⟨hy i,hq i⟩⟩
  obtain ⟨hdur,hp⟩ := turn_goal d hs w hw W A hh (fun _ => f)
    (fun _ => hf.valid) (h.tracks hs hh) b c ht
  obtain ⟨i,he,he'⟩ := ((Metric.tendsto_nhds.mp hdur δ hd).and
    (Metric.tendsto_nhds.mp (hp x hx) δ hd)).exists
  exact hn' i ⟨by simpa only [Real.dist_eq] using he,by simpa only [Real.dist_eq] using he'⟩

end PeriodicFronts
