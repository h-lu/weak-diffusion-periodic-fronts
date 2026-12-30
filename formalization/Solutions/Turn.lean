module
public import Solutions.TurnIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The one-turn estimate for every prescribed convergent sample
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ : ℝ}
  {w : ℝ → ℝ} {a b c : ℕ → ℝ} {j : ℕ → ℕ}

theorem Plan.Sample.Legal.reindex (h : A.Legal W) (hj : Tendsto j atTop atTop) :
    (A.along j).Legal W :=
  ⟨⟨fun i => h.1.1 (j i),h.1.2.1.comp hj,h.1.2.2.comp hj⟩,fun i => h.2 (j i)⟩

theorem Plan.Tracks.reindex (h : Tracks A G) (hj : Tendsto j atTop atTop) :
    Tracks (A.along j) G :=
  fun k a ha b hb δ hd => hj.eventually (h k a ha b hb δ hd)

theorem SampleTurn.reindex (h : SampleTurn A W τ a b c) (hj : Tendsto j atTop atTop) :
    SampleTurn (A.along j) W τ (a ∘ j) (b ∘ j) (c ∘ j) :=
  ⟨fun i => h.turns (j i),h.time.comp hj⟩

theorem SampleTurn.of_tracks (ht : SampleTurn A W τ a b c) (hs : floorS d < sLow)
    (hw : Speed w) (hl : A.Legal W) (hg : ∀ t, (G t).Valid d) (hp : Tracks A G)
    (hy : y ∈ levels) :
    Tendsto (fun i => (c i-a i, ∫ t in (a i)..(c i), A.measuredP y i t)) atTop
      (𝓝 ((G τ).travel w,(G τ).travel w*(G τ).mean w y)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨l,hl',k,M,H,h⟩ := (hl.reindex hj).compact_readout hs
  have he := ((hp.reindex hj).along hl').same h.tracks hg h.valid τ
  rw [he.duration,he.mean w hy]
  have ht' := (ht.reindex hj).reindex hl'.tendsto_atTop
  exact ⟨l,(ht'.duration h hs hw).prodMk_nhds (ht'.pressure h hs hw hy)⟩

theorem turn_goal : TurnGoal := by
  intro d hs w hw W A hl G hg hp b c ht
  have hu : SampleTurn A W 0 A.origin b c := by
    refine ⟨ht,?_⟩
    simp only [Sample.diffusionTime,sub_self,mul_zero]
    exact tendsto_const_nhds
  refine ⟨(continuous_fst.tendsto _).comp (hu.of_tracks hs hw hl hg hp zero_level),fun y hy => ?_⟩
  have he := (continuous_snd.tendsto _).comp (hu.of_tracks hs hw hl hg hp hy)
  refine he.congr fun i => ?_
  have hac := (hu.legs i).1.trans (hu.legs i).2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hac.le]
  rfl

end PeriodicFronts
