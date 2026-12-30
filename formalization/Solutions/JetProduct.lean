module
public import Solutions.JetGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The product rule with the undifferentiated leading coefficient separated
-/

@[expose] public noncomputable section
namespace PeriodicFronts.SpaceJet
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {ι : Type*} {n m : ℕ} {f g w v : ι → ℝ → ℝ}

structure Through (n : ℕ) (f : ι → ℝ → ℝ) : Prop where
  smooth : Smooth f
  bound : ∀ i ≤ n, Growth 1 (dx i f)

structure Top (n : ℕ) (w f : ι → ℝ → ℝ) : Prop extends Through n f where
  last : Growth w (dx (n+1) f)

def term (f g : ι → ℝ → ℝ) (n j : ℕ) :=
  (fun (_ : ι) (_ : ℝ) => (n.choose j:ℝ)) * dx j f * dx (n-j) g

theorem leibniz (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    dx n (f*g) = ∑ j ∈ Finset.range (n+1), term f g n j := by
  ext i x
  simp only [dx,Pi.mul_apply,Finset.sum_apply,term]
  exact iteratedDeriv_mul ((hf i).of_le (by simp)).contDiffAt ((hg i).of_le (by simp)).contDiffAt

theorem leibniz_tail (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    dx (n+1) (f*g) - f*dx (n+1) g =
      ∑ j ∈ Finset.range (n+1), term f g (n+1) (j+1) := by
  rw [leibniz hf hg,Finset.sum_range_succ']
  rw [show term f g (n+1) 0 = f*dx (n+1) g by ext; simp [term,dx_zero],add_sub_cancel_right]

namespace Through

theorem mono (hf : Through n f) (hm : m ≤ n) : Through m f :=
  ⟨hf.smooth,fun _ hi => hf.bound _ (hi.trans hm)⟩

theorem base (hf : Through n f) : Growth 1 f := by simpa [dx_zero] using hf.bound 0 (Nat.zero_le _)

theorem start (hs : Smooth f) (hf : Growth 1 f) : Through 0 f := by
  refine ⟨hs,fun j hj => ?_⟩
  simpa only [Nat.eq_zero_of_le_zero hj,dx_zero] using hf

theorem succ (hf : Through n f) (hg : Growth 1 (dx (n+1) f)) : Through (n+1) f := by
  refine ⟨hf.smooth,fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl|h
  · exact hg
  exact hf.bound _ (Nat.le_of_lt_succ h)

theorem top (hf : Through (n+1) f) (hw : 1 ≤ w) : Top n w f :=
  ⟨hf.mono (Nat.le_succ _),(hf.bound _ le_rfl).mono hw⟩

theorem add (hf : Through n f) (hg : Through n g) : Through n (f+g) := by
  refine ⟨hf.smooth.add hg.smooth,fun j hj => ?_⟩
  rw [dx_add hf.smooth hg.smooth]
  exact (hf.bound j hj).add (hg.bound j hj)

theorem sub (hf : Through n f) (hg : Through n g) : Through n (f-g) := by
  refine ⟨hf.smooth.sub hg.smooth,fun j hj => ?_⟩
  rw [dx_sub hf.smooth hg.smooth]
  exact (hf.bound j hj).sub (hg.bound j hj)

theorem mul (hf : Through n f) (hg : Through n g) : Through n (f*g) := by
  refine ⟨hf.smooth.mul hg.smooth,fun j hj => ?_⟩
  rw [leibniz hf.smooth hg.smooth]
  apply Growth.sum _ _ zero_le_one
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact ((Growth.const _).left (hf.bound i (hi'.trans hj))).left
    (hg.bound (j-i) ((Nat.sub_le _ _).trans hj))

end Through

namespace Top

theorem bound_all (hf : Top n w f) (hw : 1 ≤ w) (hj : m ≤ n+1) : Growth w (dx m f) := by
  rcases hj.eq_or_lt with rfl|h
  · exact hf.last
  exact (hf.bound _ (Nat.le_of_lt_succ h)).mono hw

theorem remainder (hf : Top n w f) (hw : 1 ≤ w) (hg : Smooth g) (hv : 1 ≤ v)
    (hb : ∀ j ≤ n, Growth v (dx j g)) :
    Growth (w*v) (dx (n+1) (f*g)-f*dx (n+1) g) := by
  rw [leibniz_tail hf.smooth hg]
  have hh : 0 ≤ w*v := fun i x => mul_nonneg (zero_le_one.trans (hw i x))
    (zero_le_one.trans (hv i x))
  apply Growth.sum _ _ hh
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact ((Growth.const _).left (hf.bound_all hw (m := i+1) (by omega))).mul
    (hb (n+1-(i+1)) (by omega))

theorem add (hf : Top n w f) (hg : Top n w g) : Top n w (f+g) := by
  refine ⟨hf.toThrough.add hg.toThrough,?_⟩
  rw [dx_add hf.smooth hg.smooth]
  exact hf.last.add hg.last

theorem mul (hf : Top n w f) (hg : Top n w g) (hw : 1 ≤ w) : Top n w (f*g) := by
  refine ⟨hf.toThrough.mul hg.toThrough,?_⟩
  have he := hf.remainder hw hg.smooth (le_refl 1) hg.bound
  rw [mul_one] at he
  simpa only [sub_add_cancel] using he.add (hf.toThrough.base.left hg.last)

end Top
end PeriodicFronts.SpaceJet
