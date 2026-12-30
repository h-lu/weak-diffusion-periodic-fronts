module
public import Solutions.SecantComparison
public import Solutions.PointTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite differences and the given jet distance in both directions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Strong
variable {f g u₀ v₀ : ℝ → ℝ} {i j : ℕ} {n m₀ : ST}

def Orders (f : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ j : ℕ, j ≤ 2 → Bound₂ (diffN h j f) (C*h^j)

theorem Orders.congr (h : Orders f C) (he : f =ᵐ[volume] g) : Orders g C :=
  fun r hr j hj => (h r hr j hj).congr (diffN_congr he r j)

theorem Orders.zero (h : Orders f C) : Bound₂ f C := by
  simpa only [diffN_zero,pow_zero,mul_one] using h 1 one_pos 0 (by decide)

theorem Orders.add (hf : Orders f C) (hg : Orders g K) : Orders (fun x => f x+g x) (C+K) := by
  intro a ha j hj
  rw [diffN_add,add_mul]
  exact (hf a ha j hj).add (hg a ha j hj)

theorem Orders.sub (hf : Orders f C) (hg : Orders g K) : Orders (fun x => f x-g x) (C+K) := by
  intro a ha j hj
  rw [diffN_sub,add_mul]
  exact (hf a ha j hj).sub (hg a ha j hj)

theorem Orders.weaken (hf : Orders f C) (h : C ≤ K) : Orders f K :=
  fun a ha j hj => (hf a ha j hj).weaken (mul_le_mul_of_nonneg_right h (by positivity))

theorem jet_parts (p q : X d) :
    dist (jet p).fst (jet q).fst ≤ dist (jet p) (jet q) ∧
    dist (jet p).snd.fst (jet q).snd.fst ≤ dist (jet p) (jet q) ∧
    dist (jet p).snd.snd (jet q).snd.snd ≤ dist (jet p) (jet q) := by
  refine ⟨?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ dist_nonneg <;> rw [jet_dist_sq] <;>
    nlinarith [sq_nonneg (dist (jet p).fst (jet q).fst),
      sq_nonneg (dist (jet p).snd.fst (jet q).snd.fst),
      sq_nonneg (dist (jet p).snd.snd (jet q).snd.snd)]

theorem jet_le (p q : X d) : dist (jet p) (jet q) ≤ dist p q := by
  rw [dist_regular]
  exact le_add_of_nonneg_left dist_nonneg

theorem zero_eq (p q : X d) : dist (jet p).fst (jet q).fst = size₂ (deltaN p q) := by
  unfold jet
  rw [l2_dist_version p.property.1 q.property.1]
  simp only [sub_sub_sub_cancel_right]
  rfl

theorem delta_orders (p q : X d) : Orders (deltaN p q) (dist (jet p) (jet q)) := by
  obtain ⟨h₀,h₁,h₂⟩ := jet_parts p q
  have hd := (dxX_slide p).sub (dxX_slide q)
  have he := (dxxX_slide p).sub (dxxX_slide q)
  have h₁' : size₂ (fun z => dxX p z - dxX q z) ≤ dist (jet p) (jet q) :=
    (jet_entry_dist p q 1).le.trans h₁
  have h₂' : size₂ (fun z => dxxX p z - dxxX q z) ≤ dist (jet p) (jet q) :=
    (jet_entry_dist p q 2).le.trans h₂
  intro a ha j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [diffN_zero,pow_zero,mul_one]
    exact ⟨(density_difference₂ _ _).1,(zero_eq p q).ge.trans h₀⟩
  · rw [diffN_one,pow_one]
    exact (hd.inc_bound ha).weaken (mul_le_mul_of_nonneg_right h₁' ha.le)
  exact (hd.double_bound he ha).weaken (mul_le_mul_of_nonneg_right h₂' (sq_nonneg _))

theorem Orders.jet_bound (hf : Orders f C) (he : f =ᵐ[volume] deltaN p q) :
    dist (jet p) (jet q) ≤ 3*C := by
  have h := hf.congr he
  have h₀ := h.zero.2
  rw [← zero_eq] at h₀
  have h₁ := jet_entry_estimate p q (.inl rfl) (fun a ha => h a ha 1 (by decide))
  have h₂ := jet_entry_estimate p q (.inr rfl) (fun a ha => h a ha 2 (by decide))
  norm_num [jet_entry_dist] at h₁ h₂
  linarith only [jet_dist_le p q,h₀,h₁,h₂]

end Strong

end Attract

end PeriodicFronts
