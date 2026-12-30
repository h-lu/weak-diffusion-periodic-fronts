module
public import Solutions.Averaging
public import Solutions.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical first returns and the constancy of their diffusion-scale limits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G H : ℝ → Shape} {k M τ T : ℝ}
  {w U : ℝ → ℝ} {P : ℝ → ℝ → Prop}

instance : quadrant.IsCountablyGenerated := by unfold quadrant; infer_instance
instance : quadrant.NeBot := by unfold quadrant; infer_instance

theorem Plan.small_of_no_bad_sequence
    (h : ∀ u v : ℕ → ℝ, Approach u v → (∀ i, ¬P (u i) (v i)) → False) : Small P := by
  by_contra hh
  rw [small_iff] at hh
  obtain ⟨z,hz,he⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hh).and_eventually positive_params)
  exact h _ _ ⟨fun i => (he i).2,visc_zero.comp hz,relax_zero.comp hz⟩ (fun i => (he i).1)

theorem Plan.Small.sample (h : Small P) : ∃ u v : ℕ → ℝ, Approach u v ∧ ∀ i, P (u i) (v i) := by
  obtain ⟨z,hz,he⟩ := exists_seq_forall_of_frequently (h.ev.and positive_params).frequently
  exact ⟨_,_,⟨fun i => (he i).2,visc_zero.comp hz,relax_zero.comp hz⟩,fun i => (he i).1⟩

theorem Plan.FirstReturn.bound (h : FirstReturn W ε η Y T) :
    0 < T ∧ T ≤ 2*W.long := by
  obtain ⟨_,_,hp,_,a,b,ht⟩ := h
  exact ⟨hp.1,by linarith only [ht.1.2,ht.2.1.2]⟩

theorem Plan.Tracks.congr (h : Tracks A G) (he : ∀ t, EqOn (G t).M (H t).M levels) :
    Tracks A H := by
  have hm (t : ℝ) (y : ℝ) (hy : y ∈ levels) : (G t).M =ᶠ[𝓝 y] (H t).M := by
    filter_upwards [isOpen_Ioo.mem_nhds (levels_open hy)] with x hx
    rw [← (G t).M_abs,he t ⟨abs_nonneg _,abs_lt.mpr hx⟩,(H t).M_abs]
  intro m a ha b hb δ hd
  filter_upwards [h m a ha b hb δ hd] with i hi t ht y hy
  rw [← (hm t y ⟨hy.1,hy.2.trans_lt hb.2⟩).iteratedDeriv_eq m]
  exact hi t ht y hy

theorem Plan.Sample.Legal.sample_state (h : A.Legal W) (i : ℕ) (τ : ℝ) (hy : y ∈ levels) :
    let p := A.Y i (A.physicalTime i τ)
    A.M i τ y = levelCost p y/B y-stateR p := by
  obtain ⟨_,hn⟩ := h.profile i
  rw [M,abs_of_nonneg hy.1]
  exact (h.2 i).2.potential_identity hn _ hy

theorem SampleLimit.constant (h : SampleLimit A W k M G) {T : ℕ → ℝ}
    (hr : ∀ i, FirstReturn W (A.ε i) (A.η i) (A.Y i) (T i)) (τ : ℝ) :
    SameShape (G τ) (G 0) := by
  choose t ht he using fun i =>
    (hr i).2.2.1.2.1.exists_mem_Ico (hr i).bound.1 (A.physicalTime i τ) (A.origin i)
  have hm : Tendsto (fun i => A.diffusionTime i (t i)) atTop (𝓝 0) := by
    have hh := h.legal.1.2.1.mul_const (2*W.long)
    rw [zero_mul] at hh
    apply squeeze_zero _ _ hh
    · intro i
      exact mul_nonneg (h.legal.1.1 i).1.le (sub_nonneg.mpr (ht i).1)
    exact fun i => mul_le_mul_of_nonneg_left (by linarith [(ht i).2,(hr i).bound.2])
      (h.legal.1.1 i).1.le
  refine (h.valid τ).same (h.valid 0) fun y hy =>
    tendsto_nhds_unique_of_eventuallyEq (h.tracks.point τ hy)
      ((h.values hy).along (mem_univ 0) tendsto_id hm) ?_
  refine Eventually.of_forall fun i => ?_
  dsimp only [id]
  rw [h.legal.sample_state _ _ hy,h.legal.sample_state _ _ hy,h.legal.physical_diffusion,he i]

end PeriodicFronts
