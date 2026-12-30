module
public import Solutions.TwinResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating clamped observation tests over a whole turn
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

variable {Z₁ : Sample d} {J : ℕ → ℝ → ℝ}

theorem reindexed_test {τ : ℝ} (hh : SampleIntegrand Z₁ τ J g) (hσ : StrictMono σ) :
    SampleIntegrand (Z₁.along σ) τ (J ∘ σ) g := by
  obtain ⟨C,hC⟩ := hh.bounded
  exact ⟨fun i => hh.cont (σ i),⟨C,hσ.tendsto_atTop.eventually hC⟩,hh.limit_cont,
    fun j hj b ht s hs hv => hh.point _ (hσ.tendsto_atTop.comp hj) b ht s hs hv⟩

theorem sensor_test (ha : Z₁.Legal W) (hg : ContinuousOn g band) :
    SampleIntegrand Z₁ 0 (fun i t => clampBand g (sensor (Z₁.Y i) t)) g := by
  obtain ⟨C,hC⟩ := clampBand_bound hg
  refine ⟨fun i => (clampBand_cont hg).comp (continuous_iff_continuousAt.mpr
    (fun t => (ha.obs_speed i t).continuousAt)),
    ⟨C,Eventually.of_forall fun _ _ => hC _⟩,hg,fun j _ b _ s hs hv => ?_⟩
  rw [← clampBand_eq g hs]
  exact ((clampBand_cont hg).tendsto _).comp hv

theorem Station.transfer (hs : Station d F) (hw : Speed w) (ha : Z₁.Legal W)
    (ht : SampleTurn Z₁ W 0 T U S) (hu : SampleIntegrand Z₁ 0 J g) :
    Tendsto (fun i => ∫ t in Icc (T i) (S i), J i t) atTop
      (𝓝 (∫ s in band, w s * F.j s * g s)) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨σ,hσ,hk⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨τ,hτ,k,K,G,hG⟩ := (ha.along hk).compact_readout hs.low
  have ht' := (ht.reindex hk.tendsto_atTop).reindex hτ.tendsto_atTop
  have hl := ht'.integral hG hs.low (reindexed_test (reindexed_test hu hk) hτ) hw
  have he := hs.fixed G hG.occurs 0
  have hf : EqOn (fun s => w s * (G 0).j s * g s) (fun s => w s * F.j s * g s) band := by
    intro s hv
    simp only [Shape.j,he.2.2.2 hv]
  rw [setIntegral_congr_fun (show MeasurableSet band from measurableSet_Icc) hf] at hl
  refine ⟨σ ∘ τ,hl.congr fun i => ?_⟩
  have hb := (ht.legs (j (σ (τ i)))).1.trans (ht.legs (j (σ (τ i)))).2
  simp only [Function.comp_apply,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hb.le]

def Family.observed (A : Family d) (g : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  clampBand g (sensor (A.H i).P.Y t)

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem sample_turn (N : ℕ → ℤ) :
    SampleTurn (A.primary (A.start N)) W 0 (A.start N) (A.middle N) (A.finish N) :=
  ⟨fun i => (h₀.good i).fst.turn (N i),origin_time (A.primary (A.start N))⟩

theorem transfer (hs : Station d F) (hw : Speed w) (N : ℕ → ℤ)
    (hg : ContinuousOn g band) :
    Tendsto (fun i => ∫ t in Icc (A.start N i) (A.finish N i), A.observed g i t) atTop
      (𝓝 (∫ s in band, w s*F.j s*g s)) :=
  hs.transfer hw (h₀.primary_legal _) (h₀.sample_turn N) (sensor_test (h₀.primary_legal _) hg)

end Family.Valid

end Twin

end PeriodicFronts
