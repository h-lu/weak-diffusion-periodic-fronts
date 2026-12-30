module
public import Solutions.PeriodicSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A stationary shape from actual first returns in the independent parameter limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M : ℝ} {w : ℝ → ℝ}
  {u v T : ℕ → ℝ} {Φ : ℕ → ℝ → X d}

theorem Plan.Occurs.anchor {f : Shape} (h : Occurs d (fun _ => f))
    (hs : floorS d < sLow) (hw : Speed w) : Anchor d w f := by
  have hv := h.1 0
  have ha := h.averaged hs hw 0
  refine ⟨h,ha.1,hv.stationary hw (fun y hy => ?_)⟩
  have hd := (ha.2.2 _ hy).2.unique (hasDerivAt_const (0:ℝ) (f.M y))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by norm_num))

theorem SampleLimit.anchor (h : SampleLimit A W k M G)
    (hr : ∀ i, FirstReturn W (A.ε i) (A.η i) (A.Y i) (T i))
    (hs : floorS d < sLow) (hw : Speed w) : Anchor d w (G 0) := by
  have hh : Tracks A (fun _ => G 0) := h.tracks.congr fun t => (h.constant hr t).1
  have he : Occurs d (fun _ => G 0) := ⟨fun _ => h.valid 0,W,A,h.legal,hh⟩
  exact he.anchor hs hw

theorem sample_first_returns (ha : Approach u v)
    (hr : ∀ i, FirstReturn W (u i) (v i) (Φ i) (T i)) :
    ∃ (o b : ℕ → ℝ) (Q : ℕ → Positions) (z : ℕ → ℝ → ℝ),
      let A : Sample d := ⟨u,v,o,Φ,Q,z⟩
      A.Legal W ∧ SampleTurn A W 0 o b (fun i => o i+T i) := by
  choose o b ht using fun i => (hr i).2.2.2.2
  choose Q z hq using fun i => (hr i).2.1.2.1.inverse (ha.1 i).1 (ha.1 i).2
  refine ⟨o,b,Q,z,⟨ha,fun i => ⟨(hr i).2.1,hq i⟩⟩,ht,?_⟩
  simp only [Sample.diffusionTime,sub_self,mul_zero]
  exact tendsto_const_nhds

theorem anchor_goal : AnchorGoal := by
  intro d hs w hw
  obtain ⟨W,he⟩ := existence_goal d hs
  obtain ⟨u,v,ha,h⟩ := he.sample
  choose Φ T hr using h
  obtain ⟨o,b,Q,z,hl,_⟩ := sample_first_returns ha hr
  obtain ⟨i,hi,k,M,G,hg⟩ := hl.compact_readout hs
  exact ⟨G 0,hg.anchor (T := T ∘ i) (fun j => hr (i j)) hs hw⟩

end PeriodicFronts
