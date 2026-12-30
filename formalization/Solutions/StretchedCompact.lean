module
public import Solutions.SmoothLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Compactness of the translated rescaled profiles in diffusion time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

open SpaceJet
variable {k M : ℝ} {W : Window} {A : Sample d}

theorem plane_lipschitz {u v : ST} {D E : ℝ} (hD : 0 < D) (hE : 0 < E)
    (ht : ∀ t x, HasDerivAt (fun a => u a x) (v t x) t)
    (hs : Smooth u) (hv : ∀ t x, |v t x| ≤ D) (hu : ∀ t x, |deriv (u t) x| ≤ E)
    (a : ℝ) (p q : ℝ × ℝ) :
    dist (u (a+p.1) p.2) (u (a+q.1) q.2) ≤ (D+E)*dist p q := by
  have h₁ := slope_bound (f := fun s => u s p.2) (fun s => ht s p.2)
    (fun t => hv t p.2) (a+q.1) (a+p.1)
  rw [add_sub_add_left_eq_sub] at h₁
  have h₂ := slope_bound (fun x => ((hs (a+q.1)).differentiable (by simp) x).hasDerivAt)
    (hu (a+q.1)) q.2 p.2
  rw [Prod.dist_eq,Real.dist_eq p.1,Real.dist_eq p.2,add_mul]
  apply le_trans (dist_triangle _ (u (a+q.1) p.2) _)
  rw [Real.dist_eq,Real.dist_eq]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le))
    (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hE.le))

theorem Stretched.compact (hk : 0 < k) (hM : 0 < M) (P : ℕ → Stretched k M) (a : ℕ → ℝ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ g : ST,
      SmoothLimit univ (fun i t => (P (j i)).u (a (j i)+t)) g := by
  choose C hc hB using fun n => (Stretched.spatial_estimates hk hM n).bound _ le_rfl
  choose D hd hV using fun n => (Stretched.temporal_estimates hk hM n).bound _ le_rfl
  let F (i : ℕ) (t : ℝ) := (P i).u (a i+t)
  let J (n i : ℕ) := Function.uncurry (dx n (F i))
  have hb (n i : ℕ) (p : ℝ × ℝ) : |J n i p| ≤ C n := by
    simpa only [J,F,Function.uncurry,dx,Stretched.U,Pi.one_apply,mul_one] using
      hB n (P i,a i+p.1) p.2
  have hl (n i : ℕ) (p q : ℝ × ℝ) : dist (J n i p) (J n i q) ≤
      (D n+C (n+1))*dist p q := by
    apply plane_lipschitz (u := dx n (P i).u) (v := dx n (fun s => Stretched.velocity (P i,s)))
      (hd n) (hc (n+1)) (commute (P i).smooth (P i).time_eq n) _ _ _ (a i) p q
    · exact fun t => Stretched.spatial.diff n (P i,t)
    · intro t x
      simpa only [dx,Pi.one_apply,mul_one] using hV n (P i,t) x
    · intro t x
      simpa only [dx,iteratedDeriv_succ,Stretched.U,Pi.one_apply,mul_one] using hB (n+1) (P i,t) x
  obtain ⟨j,hj,g,hg⟩ := uniform_diagonal J C (fun n => D n + C (n+1))
    (fun n => add_pos (hd _) (hc _)) hb hl
  exact ⟨j,hj,_,SmoothLimit.of_all (g := fun n => Function.curry (g n))
    (fun i t => Stretched.spatial (P (j i),a (j i)+t)) hg⟩


namespace Plan.Sample

def physicalTime (A : Sample d) (i : ℕ) (τ : ℝ) := A.origin i + τ / A.ε i

def stretched (A : Sample d) (i : ℕ) (τ : ℝ) :=
  rescaled (A.ε i) (A.Q i) (A.ε i * A.origin i + τ)

def deviation (A : Sample d) (i : ℕ) (τ : ℝ) :=
  centered (A.Q i) (A.physicalTime i τ)

namespace Legal

theorem along (h : A.Legal W) {j : ℕ → ℕ} (hj : StrictMono j) : (A.along j).Legal W :=
  ⟨⟨fun i => h.1.1 (j i),h.1.2.1.comp hj.tendsto_atTop,h.1.2.2.comp hj.tendsto_atTop⟩,
    fun i => h.2 (j i)⟩

theorem compact (h : A.Legal W) (hs : floorS d < sLow) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ g : ST, SmoothLimit univ (A.along j).stretched g := by
  obtain ⟨k,M,hk,hM,he⟩ := stretched_small d hs W
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.along h.1)
  let l := fun i : ℕ => N+i
  have hl : StrictMono l := fun _ _ hab => Nat.add_lt_add_left hab N
  choose P hP using fun i => (hN (l i) (Nat.le_add_right _ _)
    (A.Y (l i)) (h.2 (l i)).1 _ _ (h.2 (l i)).2).2
  obtain ⟨j,hj,g,hg⟩ := Stretched.compact hk hM P (fun i => A.ε (l i)*A.origin (l i))
  refine ⟨l ∘ j,hl.comp hj,g,?_⟩
  simp_rw [hP] at hg
  exact hg

theorem deviation_eq (h : A.Legal W) (i : ℕ) (τ x : ℝ) :
    A.stretched i τ x = B (tanh x)*A.deviation i τ (tanh x) := by
  rw [stretched,rescaled,deviation,physicalTime,add_div,mul_div_cancel_left₀ _ (h.1.1 i).1.ne']

end Legal
end Plan.Sample
end PeriodicFronts
