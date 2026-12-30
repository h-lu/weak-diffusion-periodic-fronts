module
public import Solutions.ModulusEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniform growth of spatial derivatives for an arbitrary indexed family
-/

@[expose] public noncomputable section
namespace PeriodicFronts.SpaceJet
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {ι : Type*} {n m : ℕ} {f g w v : ι → ℝ → ℝ}

def dx (n : ℕ) (f : ι → ℝ → ℝ) (i : ι) := iteratedDeriv n (f i)

def Smooth (f : ι → ℝ → ℝ) : Prop := ∀ i, ContDiff ℝ ∞ (f i)

def Growth (w f : ι → ℝ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ i x, |f i x| ≤ C*w i x

theorem dx_zero (f : ι → ℝ → ℝ) : dx 0 f = f := by
  ext
  simp [dx]

theorem dx_succ (n : ℕ) (f : ι → ℝ → ℝ) : dx (n+1) f = dx 1 (dx n f) := by
  ext
  simp [dx,iteratedDeriv_succ]

theorem dx_succ' (n : ℕ) (f : ι → ℝ → ℝ) : dx (n+1) f = dx n (dx 1 f) := by
  ext
  simp [dx,iteratedDeriv_succ']

theorem dx_one (f : ι → ℝ → ℝ) (i : ι) : dx 1 f i = deriv (f i) := by
  simp [dx]

theorem Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (f*g) := fun i => (hf i).mul (hg i)
theorem Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) := fun i => (hf i).add (hg i)
theorem Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) := fun i => (hf i).sub (hg i)
theorem Smooth.diff (hf : Smooth f) (n : ℕ) : Smooth (dx n f) := by
  induction n with
  | zero => rwa [dx_zero]
  | succ n ih =>
    rw [dx_succ]
    intro i
    rw [dx_one]
    exact contDiff_iff_contDiffAt.mpr fun _ => smooth_derivAt (ih i).contDiffAt

theorem dx_add (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    dx n (f+g) = dx n f+dx n g := by
  ext i x
  exact iteratedDeriv_add ((hf i).of_le (by simp)).contDiffAt ((hg i).of_le (by simp)).contDiffAt

theorem dx_sub (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    dx n (f-g) = dx n f-dx n g := by
  ext i x
  exact iteratedDeriv_sub ((hf i).of_le (by simp)).contDiffAt ((hg i).of_le (by simp)).contDiffAt

namespace Growth

theorem mono (hf : Growth w f) (h : w ≤ v) : Growth v f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i x => (hf _ _).trans (mul_le_mul_of_nonneg_left (h i x) hC.le)⟩

theorem of_le {C : ℝ} (hp : 0 < C) (hf : ∀ i x, |f i x| ≤ C) : Growth 1 f :=
  ⟨C,hp,fun i x => by simpa using hf i x⟩

theorem zero (h : 0 ≤ w) : Growth w 0 :=
  ⟨1,one_pos,fun i x => by simpa using h i x⟩

theorem add (hf : Growth w f) (hg : Growth w g) : Growth w (f+g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,by positivity,fun i x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _ _) (hg _ _))

theorem neg (hf : Growth w f) : Growth w (-f) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i x => by simpa using hf i x⟩

theorem sub (hf : Growth w f) (hg : Growth w g) : Growth w (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Growth w f) (hg : Growth v g) : Growth (w*v) (f*g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,by positivity,fun i x => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hf _ _) (hg _ _) (abs_nonneg _) ((abs_nonneg _).trans (hf _ _))

theorem left (hf : Growth 1 f) (hg : Growth v g) : Growth v (f*g) := by
  simpa only [one_mul] using hf.mul hg

theorem right (hf : Growth v f) (hg : Growth 1 g) : Growth v (f*g) := by
  simpa only [mul_one] using hf.mul hg

theorem const (c : ℝ) : Growth 1 (fun (_ : ι) (_ : ℝ) => c) :=
  of_le (lt_max_of_lt_right one_pos) (fun _ _ => le_max_left |c| 1)

theorem sum {α : Type*} (s : Finset α) (F : α → ι → ℝ → ℝ) (hw : 0 ≤ w)
    (h : ∀ i ∈ s, Growth w (F i)) : Growth w (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hw
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i
      (Finset.mem_insert_of_mem hi)))

end Growth
end PeriodicFronts.SpaceJet
