module
public import Solutions.JetProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for reciprocal families with a positive separation from zero
-/

@[expose] public noncomputable section
namespace PeriodicFronts.SpaceJet
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {ι : Type*} {n m : ℕ} {f g w v : ι → ℝ → ℝ}

theorem Through.scalar {c : ι → ℝ} {C : ℝ} (hC : 0 < C) (hc : ∀ i, |c i| ≤ C) (n : ℕ) :
    Through n (fun i _ => c i) := by
  refine ⟨fun _ => contDiff_const,fun j _ => Growth.of_le hC (fun i x => ?_)⟩
  simp only [dx,iteratedDeriv_const]
  split
  · exact hc i
  · simpa using hC.le

theorem Through.const (c : ℝ) (n : ℕ) : Through n (fun (_ : ι) _ => c) :=
  Through.scalar (lt_max_of_lt_right one_pos) (fun _ => le_max_left |c| 1) n

theorem Top.reciprocal (hf : Top n w f) (hw : 1 ≤ w) (hg : Through n (f⁻¹))
    (hp : ∀ i x, 0 < f i x) : Top n w (f⁻¹) := by
  refine ⟨hg,?_⟩
  have hh := hf.remainder hw hg.smooth (le_refl 1) hg.bound
  have he : f*f⁻¹ = (fun _ _ => 1) := by
    ext i x
    exact mul_inv_cancel₀ (hp _ _).ne'
  have hz : dx (n+1) (f*f⁻¹) = 0 := by
    rw [he]
    ext i x
    simp [dx,iteratedDeriv_const]
  rw [mul_one,hz,zero_sub] at hh
  have ht := hg.base.left hh.neg
  rw [neg_neg,← mul_assoc,mul_comm (f⁻¹),he,show (fun (_ : ι) (_ : ℝ) => (1:ℝ)) =
    (1 : ι → ℝ → ℝ) from rfl,one_mul] at ht
  exact ht

theorem Through.inv (hf : Through n f) {k : ℝ} (hk : 0 < k)
    (hl : ∀ i x, k ≤ f i x) : Through n (f⁻¹) := by
  have hp (i : ι) (x : ℝ) := hk.trans_le (hl i x)
  induction n with
  | zero =>
    refine Through.start (fun i => (hf.smooth i).inv (fun _ => (hp _ _).ne'))
      (Growth.of_le (inv_pos.mpr hk) fun i x => ?_)
    change |(f i x)⁻¹| ≤ k⁻¹
    rw [abs_of_pos (inv_pos.mpr (hp _ _))]
    exact inv_anti₀ hk (hl _ _)
  | succ n ih =>
    have hi := ih (hf.mono (Nat.le_succ _))
    exact hi.succ (((hf.top (le_refl 1)).reciprocal le_rfl hi hp).last)

theorem Top.inv (hf : Top n w f) (hw : 1 ≤ w) {k : ℝ} (hk : 0 < k)
    (hl : ∀ i x, k ≤ f i x) : Top n w (f⁻¹) :=
  hf.reciprocal hw (hf.toThrough.inv hk hl) (fun i x => hk.trans_le (hl i x))

theorem Through.derivative (hf : Through (n+1) f) : Through n (dx 1 f) := by
  refine ⟨hf.smooth.diff _,fun j hj => ?_⟩
  rw [← dx_succ']
  exact hf.bound _ (Nat.succ_le_succ hj)

theorem slope_growth (hf : Top n w f) (hw : 1 ≤ w) (j : ℕ) (hj : j ≤ n) :
    Growth w (dx j (dx 1 f)) := by
  rw [← dx_succ']
  exact hf.bound_all hw (Nat.succ_le_succ hj)

theorem flux_error (hf : Top n w f) (hg : Top n w g) (hw : 1 ≤ w) :
    Growth (w*w) (dx (n+1) (f*dx 1 g)-f*dx (n+2) g) := by
  rw [dx_succ' (n+1) g]
  exact hf.remainder hw (hg.smooth.diff _) hw (slope_growth hg hw)

end PeriodicFronts.SpaceJet
