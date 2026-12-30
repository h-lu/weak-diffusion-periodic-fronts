module
public import Solutions.GridShellExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Assembly of the scaled data and the quadratic tests
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}
variable {K : ShellData} {P₀ P₁ P₂ : Band} {i₀ r₀ u₀ v₀ : ℕ}

def ShellData.ok (K : ShellData) (S : Frame) : Bool :=
  decide (0 < K.large ∧ 0 < K.small) && K.shell.ok S && K.linearOK S

theorem shell_data (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hc : K.ok S = true) :
    ScaledTail.Data d f w (val K.shell.price) (val K.shell.density) (val K.shell.rate)
      (val K.large) (val K.small) (val K.shell.inward) (val K.shell.outward) := by
  simp only [ShellData.ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha,hb⟩,hk⟩,hl⟩ := hc
  obtain ⟨hp,hm,hcap,hfloor⟩ := shell_test h hn hf hw hk
  obtain ⟨hu,hv⟩ := linear_ok h hn hf hl
  exact ⟨hp,hm,nn _,pos ha,pos hb,nn _,nn _,hcap,hfloor,
    K.shell.shrink,K.shell.stretch,hu,hv⟩

def quadraticOK (A P Q L R T : Band) : Bool :=
  let B := P*A*R+L*L
  (A*A*R).le (B*T) ||
  ((B*Q).le (A*R) && (2*A*Q*R).le (T*R+B*(Q*Q)))

theorem quadratic_ok (ha : Hit P₀ a) (hs : Hit P s) (hm : Hit Q m)
    (hl : Hit P₁ l) (hr : Hit R r) (ht : Hit P₂ t)
    (hc : quadraticOK P₀ P Q P₁ R P₂ = true) : ScaledTail.TailTest a s m l r t := by
  simp only [quadraticOK,Bool.or_eq_true,Bool.and_eq_true] at hc
  have hb := ((hs.mul ha).mul hr).add hl.sq
  rcases hc with h|⟨h₁,h₂⟩
  · exact Or.inl ((ha.sq.mul hr).le (hb.mul ht) h)
  exact Or.inr ⟨(hb.mul hm).le (ha.mul hr) h₁,
    ((((numeral 2).mul ha).mul hm).mul hr).le ((ht.mul hr).add (hb.mul hm.sq)) h₂⟩

end Grid

end PeriodicFronts
