module
public import Solutions.Nonoscillatory
public import Solutions.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transporting a single circuit and the least period on a full orbit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Φ Ψ : ℝ → X d} {U : Evolution d} {T a : ℝ}

/-- No inverse on the ambient space is needed to compare periodic continuations. -/
theorem Plan.Flow.shared_state (h : Flow ε η U)
    (hp : RegularPeriodic ε η Φ) (hq : RegularPeriodic ε η Ψ)
    (he : Ψ a = Φ 0) : SameOrbit Φ Ψ := by
  obtain ⟨P,hP,hf⟩ := hp.2
  obtain ⟨Q,hQ,hg⟩ := hq.2
  have hh (s : ℝ) (hs : 0 ≤ s) : Ψ (a+s) = Φ s := by
    rw [← h.2.2.2.2 Ψ hq.1 a s hs,he,h.2.2.2.2 Φ hp.1 0 s hs,zero_add]
  have ht : Function.Periodic (fun s => Ψ (a+s)) P := by
    let f := fun s => (Ψ (a+(s+P)),Ψ (a+s))
    have hk : Function.Periodic f Q := by
      intro s
      unfold f
      rw [add_right_comm s Q P,← add_assoc a (s+P),← add_assoc a s Q,hg,hg]
    intro t
    obtain ⟨s,hs,hev⟩ := hk.exists_mem_Ico₀ hQ t
    change Ψ (a+(t+P)) = Ψ (a+t)
    have h₁ : Ψ (a+(t+P)) = Ψ (a+(s+P)) := congrArg Prod.fst hev
    have h₂ : Ψ (a+t) = Ψ (a+s) := congrArg Prod.snd hev
    rw [h₁,h₂,hh (s+P) (add_nonneg hs.1 hP.le),hh s hs.1,hf]
  have hj : Function.Periodic (fun s => (Ψ (a+s),Φ s)) P :=
    fun s => Prod.ext (ht s) (hf s)
  refine ⟨-a,fun t => ?_⟩
  obtain ⟨s,hs,hev⟩ := hj.exists_mem_Ico₀ hP (t + -a)
  have h₁ : Ψ (a+(t + -a)) = Ψ (a+s) := congrArg Prod.fst hev
  have h₂ : Φ (t + -a) = Φ s := congrArg Prod.snd hev
  rw [show a+(t + -a) = t by ring] at h₁
  rw [h₁,h₂,hh s hs.1]

theorem SameOrbit.circuit (h : SameOrbit Φ Ψ)
    (hp : RegularPeriodic ε η Φ) (hq : RegularPeriodic ε η Ψ)
    (hc : Circuit Φ T) : Circuit Ψ T := by
  obtain ⟨s,hs⟩ := h
  have he (t : ℝ) : electric Ψ t = electric Φ (t+s) := by rw [electric,electric,hs]
  have hd (t : ℝ) : deriv (electric Ψ) t = deriv (electric Φ) (t+s) := by
    rw [(hq.1.2.2.1 t (mem_univ _)).deriv,
      (hp.1.2.2.1 (t+s) (mem_univ _)).deriv,hs]
  obtain ⟨a,b,hab,hb,ha,ha',hz,hz',ht,ht',hl,hr⟩ := hc
  have ht₁ : a-s+T+s = a+T := by ring
  refine ⟨a-s,b-s,sub_lt_sub_right hab _,by linarith only [hb],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [he,sub_add_cancel]
  · rwa [hd,sub_add_cancel]
  · rwa [he,sub_add_cancel]
  · rwa [hd,sub_add_cancel]
  · rwa [he,ht₁]
  · rwa [hd,ht₁]
  · intro t hv
    rw [he]
    exact hl _ ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  intro t hv
  rw [he]
  exact hr _ ⟨by linarith only [hv.1],by linarith only [hv.2]⟩

end PeriodicFronts
