module
public import Solutions.CompleteData
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closedness of the physical Sobolev graph
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
set_option autoImplicit false
variable {d : ℝ}

theorem test_pair_cont {φ : ℝ → ℝ} (hf : Continuous φ) (hk : HasCompactSupport φ) :
    Continuous (fun u : L2 => ∫ z, φ z * u z) := by
  have hm : MemLp φ 2 volume := hf.memLp_of_hasCompactSupport hk
  refine (continuous_const (y := hm.toLp φ) |>.inner (𝕜 := ℝ)
    (continuous_id (X := L2))).congr ?_
  intro u
  dsimp only [id]
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hm.coeFn_toLp.mono fun z hz => by simp only [Real.inner_apply,hz])

theorem WeakDx.limit {u v : ℕ → L2} {a b : L2} (h : ∀ n, WeakDx (u n) (v n))
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) : WeakDx a b := by
  intro φ hc hk
  have hl := ((test_pair_cont hc.continuous hk).tendsto _).comp hv
  have hr := ((test_pair_cont (hc.continuous_deriv (by simp)) hk.deriv).tendsto _).comp hu
  exact tendsto_nhds_unique hl (hr.neg.congr fun n => (h n φ hc hk).symm)

theorem SobolevGraph.limit {u : ℕ → D d} {v : ℕ → Jet} {p : D d} {J : Jet}
    (h : ∀ n, SobolevGraph (u n) (v n)) (hu : Tendsto u atTop (𝓝 p))
    (hv : Tendsto v atTop (𝓝 J)) : SobolevGraph p J := by
  have h₀ := ((WithLp.continuous_fst 2 L2 (WithLp 2 (L2 × L2))).tendsto _).comp hv
  have h₁₂ := ((WithLp.continuous_snd 2 L2 (WithLp 2 (L2 × L2))).tendsto _).comp hv
  have h₁ := ((WithLp.continuous_fst 2 L2 L2).tendsto _).comp h₁₂
  have h₂ := ((WithLp.continuous_snd 2 L2 L2).tendsto _).comp h₁₂
  refine ⟨?_,WeakDx.limit (fun n => (h n).2.1) h₀ h₁,WeakDx.limit (fun n => (h n).2.2) h₁ h₂⟩
  obtain ⟨φ,hφ,hf⟩ := density_subsequence hu
  obtain ⟨ψ,hψ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₀.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hf,hg,ae_all_iff.mpr fun n => (h n).1] with z hz hz' hze
  exact tendsto_nhds_unique hz' (((hz.comp hψ.tendsto_atTop).sub_const (ref z)).congr
    fun n => (hze (φ (ψ n))).symm)

theorem completeX (d : ℝ) : CompleteSpace (X d) := by
  have := completeD d
  let s : Set (WithLp 1 (D d × Jet)) := {p | SobolevGraph p.fst p.snd}
  have : IsClosed s := by
    apply IsSeqClosed.isClosed
    intro u x hu hx
    exact SobolevGraph.limit (fun n => hu n) (((WithLp.continuous_fst 1 (D d) Jet).tendsto _).comp hx)
      (((WithLp.continuous_snd 1 (D d) Jet).tendsto _).comp hx)
  exact IsClosed.completeSpace_coe (s := s)

end PeriodicFronts
