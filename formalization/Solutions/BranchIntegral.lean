module
public import Solutions.SampleIntegrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two branch contributions to an arbitrary measured integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {A : Sample d} {W : Window} {G : ℝ → Shape} {k M τ s : ℝ}
  {m v u : ℝ → ℝ} {a b c : ℕ → ℝ} {f : ℕ → ℝ → ℝ}

def legFactor (g : Shape) (u m : ℝ → ℝ) (s : ℝ) := u s*g.j s / F (m s)

structure SelectedBranch (m : ℝ → ℝ) (I : Set ℝ) : Prop where
  closed : IsClosed I
  cont : ContinuousOn m band
  nonzero : ∀ s ∈ band, F (m s) ≠ 0
  identifies : ∀ s ∈ band, ∀ E ∈ I, R E = s → E = m s

theorem Outer.select_left (h : Outer m v) : SelectedBranch m (Iic eL) :=
  ⟨isClosed_Iic,h.1,fun _ hs => (h.signs hs).1.ne,fun s hs _ he he' =>
    R_left.injOn he (h.2.2 s hs).2.1 (he'.trans (h.2.2 s hs).1.symm)⟩

theorem Outer.select_right (h : Outer m v) : SelectedBranch v (Ici eR) :=
  ⟨isClosed_Ici,h.2.1,fun _ hs => (h.signs hs).2.ne',fun s hs _ he he' =>
    R_right.injOn he (h.2.2 s hs).2.2.2 (he'.trans (h.2.2 s hs).2.2.1.symm)⟩

variable {I : Set ℝ}

theorem SelectedBranch.cont_factor {g : Shape} (h : SelectedBranch m I) (hg : g.Valid d)
    (hu : ContinuousOn u band) : ContinuousOn (legFactor g u m) band :=
  (hu.mul hg.j_cont).div (continuousOn_const.mul h.cont) h.nonzero

theorem SelectedBranch.cancel {g : Shape} (h : SelectedBranch m I) (hg : g.Valid d)
    (hs : s ∈ band) (u : ℝ → ℝ) :
    u s-clampBand (legFactor g u m) s*(B (g.z s)*F (m s)) = 0 := by
  rw [clampBand_eq _ hs,legFactor,Shape.j]
  have hn := h.nonzero _ hs
  have hb := B_pos (levels_open (hg.level hs))
  field_simp
  ring


theorem SampleLimit.residual (h : SampleLimit A W k M G) (hs : floorS d < sLow)
    (hu : SampleIntegrand A τ f u) (hm : SelectedBranch m I)
    (ht : Tendsto (fun i => A.diffusionTime i (b i)) atTop (𝓝 τ))
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, electric (A.Y i) (b i) ∈ I ∧
      |R (electric (A.Y i) (b i))-sensor (A.Y i) (b i)| < δ) :
    Tendsto (fun i => f i (b i)-clampBand (legFactor (G τ) u m) (sensor (A.Y i) (b i))*
      A.speed i (b i)) atTop (𝓝 0) := by
  have hev : ∀ᶠ i in atTop, electric (A.Y i) (b i) ∈ Icc (-2) 2 :=
    (h.legal.slab hs (by norm_num : (0:ℝ)<1/2) le_rfl).mono fun i hi =>
      hi.field _ ((h.legal.2 i).1.2.1.2 (b i)).1
  have hz : Tendsto (fun i => R (electric (A.Y i) (b i))-sensor (A.Y i) (b i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [he δ hd] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi.2
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨e,_,l,hl,hl'⟩ := isCompact_Icc.tendsto_subseq' (hj.eventually hev).frequently
  let φ := j ∘ l
  have hφ : Tendsto φ atTop atTop := hj.comp hl.tendsto_atTop
  have hE : Tendsto (fun i => electric (A.Y (φ i)) (b (φ i))) atTop (𝓝 e) := hl'
  have hs' : Tendsto (fun i => sensor (A.Y (φ i)) (b (φ i))) atTop (𝓝 (R e)) := by
    have hh := ((continuous_R.tendsto _).comp hE).sub (hz.comp hφ)
    rw [sub_zero] at hh
    exact hh.congr fun i => sub_sub_cancel _ _
  have h' := h.reindex hφ
  have hR := h'.legal.band_limit hs (t := b ∘ φ) hs'
  have hI := hm.closed.mem_of_tendsto hE ((hφ.eventually (he _ one_pos)).mono fun _ hi => hi.1)
  have hp := h'.speed_limit (b := b ∘ φ) (ht.comp hφ) hR hs' hE
  have hF : F e = F (m (R e)) := congrArg F (hm.identifies _ hR _ hI rfl)
  rw [hF] at hp
  have h₁ := hu.point φ hφ (b ∘ φ) (ht.comp hφ) _ hR hs'
  have h₂ := ((clampBand_cont (hm.cont_factor (h.valid τ) hu.limit_cont)).tendsto _).comp hs'
  have h₃ := h₁.sub (h₂.mul hp)
  rw [hm.cancel (h.valid τ) hR] at h₃
  exact ⟨l,h₃⟩


structure SampleTurn (A : Sample d) (W : Window) (τ : ℝ) (a b c : ℕ → ℝ) : Prop where
  turns : ∀ i, Turn W (A.ε i) (A.η i) (A.Y i) (a i) (b i) (c i)
  time : Tendsto (fun i => A.diffusionTime i (a i)) atTop (𝓝 τ)

namespace SampleTurn
variable (ht : SampleTurn A W τ a b c)
include ht

theorem endpoints (hl : A.Legal W) :
    Tendsto (fun i => sensor (A.Y i) (a i)) atTop (𝓝 sHigh) ∧
    Tendsto (fun i => sensor (A.Y i) (b i)) atTop (𝓝 sLow) ∧
    Tendsto (fun i => sensor (A.Y i) (c i)) atTop (𝓝 sHigh) := by
  have he := W.small.tendsto.comp hl.1.tendsto
  have hh (v : ℕ → ℝ) (s : ℝ)
      (h : ∀ i, |sensor (A.Y i) (v i)-s| ≤ W.error (A.ε i) (A.η i)) :
      Tendsto (fun i => sensor (A.Y i) (v i)) atTop (𝓝 s) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact h i) he)
  have hc (i : ℕ) := (ht.turns i).2.2.2.2.2.2.2.2.2.2
  exact ⟨hh _ _ (fun i => (hc i).1),hh _ _ (fun i => (hc i).2.1),hh _ _ (fun i => (hc i).2.2)⟩

theorem interior_time (hl : A.Legal W) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc (a i) (c i)) :
    Tendsto (fun i => A.diffusionTime i (u i)) atTop (𝓝 τ) := by
  have hh : Tendsto (fun i => (u i-a i)*A.ε i) atTop (𝓝 0) := by
    apply small_mul_bounded (C := 2*W.long) hl.1.2.1
    refine Eventually.of_forall fun i => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hu i).1)]
    linarith only [(hu i).2,(ht.turns i).1.2,(ht.turns i).2.1.2]
  have hx := ht.time.add hh
  rw [add_zero] at hx
  refine hx.congr fun i => ?_
  unfold Sample.diffusionTime
  ring

theorem legs (i : ℕ) : a i < b i ∧ b i < c i :=
  ⟨sub_pos.mp (W.pos.trans_le (ht.turns i).1.1),
    sub_pos.mp (W.pos.trans_le (ht.turns i).2.1.1)⟩

end SampleTurn
end PeriodicFronts
