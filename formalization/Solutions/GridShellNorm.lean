module
public import Solutions.GridShellCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Verified exterior norm bound on a frame of cap, radius and reach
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

variable {E : Exterior}

theorem Exterior.bound (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (he : E.ok S = true) : CutCost.tailNorm d (G 0) w ≤ val E.norm := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hl,hr⟩,hc⟩,ha⟩,hb⟩,ht⟩ := he
  have hd := shell_data h hp.near (hp.occurs.1 0) hp.speed hc
  have h₁ := quadratic_ok (grid E.data.large) (grid E.data.shell.inward)
    (fraction 77 200) (grid S.cap.lo) (grid S.radius.hi) (grid E.inward) ha
  have h₂ := quadratic_ok (grid E.data.small) (grid E.data.shell.outward)
    exact_one (grid S.cap.lo) (grid S.radius.hi) (grid E.outward) hb
  norm_num only [Nat.cast_ofNat] at h₁
  have h₃ := cost_ok (grid S.cap.hi) (grid S.radius.hi)
    ((grid E.inward).add (grid E.outward)) (grid E.norm) hr ht
  exact hd.norm hp (pos hl) h.cap.1 h.cap.2 h.radius.2 (closed hr).2
    (nn _) (nn _) h₁ h₂ (nn _) h₃

def Exterior.ofTicks (q m c x e v a b u w t : ℕ) : Exterior :=
  ⟨⟨⟨tick q,tick m,tick c,tick x⟩,tick e,tick v,tick a,tick b⟩,tick u,tick w,tick t⟩

def Norm (S : Frame) (T : ℝ) :=
  ∀ ⦃d w G⦄, Recur.Peak d w G → Inside d (G 0) S →
    CutCost.tailNorm d (G 0) w ≤ T

theorem certify_norm (he : E.ok S = true) : Grid.Norm S (val E.norm) :=
  fun _ _ _ hp h => E.bound hp h he

end Grid

end PeriodicFronts
