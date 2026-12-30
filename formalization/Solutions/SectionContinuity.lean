module
public import Solutions.SectionTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Convergence of the section coordinates in the physical topology
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {P : ι → D d} {z : ι → ℝ} {M C ρ : ℝ}

theorem Front.tail_dist (hp : Front p) (hq : Front q) (x : ℝ) :
    |frontTail p x - frontTail q x| ≤ 8 * dist p q := by
  have h₁ := abs_le.mp (observe_dist p q)
  have h₂ := abs_le.mp (anchored_dist hp.diff.continuous hq.diff.continuous
    hp.version hq.version (d-x))
  rw [abs_le,frontTail,frontTail]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem Front.cost_dist (hp : Front p) (hq : Front q) (hy : y ∈ openLevels) :
    |frontCost p y - frontCost q y| ≤ 8 * dist p q := by
  rw [abs_le]
  constructor
  · have hl := (abs_le.mp (hp.tail_dist hq (frontQ p y))).1
    rw [frontCost]
    linarith only [hl,hq.cost_le hy (frontQ p y)]
  have hl := (abs_le.mp (hp.tail_dist hq (frontQ q y))).2
  rw [show frontCost q y = frontTail q (frontQ q y) + 2*(1-y)*frontQ q y from rfl]
  linarith only [hl,hp.cost_le hy (frontQ q y)]

theorem Front.cost_tendsto (hp : Front p) (he : ∀ᶠ i in l, Front (P i))
    (hl : Tendsto P l (𝓝 p)) (hy : y ∈ openLevels) :
    Tendsto (fun i => frontCost (P i) y) l (𝓝 (frontCost p y)) := by
  have hd := (tendsto_iff_dist_tendsto_zero.mp hl).const_mul 8
  rw [mul_zero] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [he] with i hi
  rw [Real.dist_eq]
  exact hi.cost_dist hp hy

theorem Front.R_tendsto (hp : Front p) (he : ∀ᶠ i in l, Front (P i))
    (hl : Tendsto P l (𝓝 p)) : Tendsto (fun i => frontR (P i)) l (𝓝 (frontR p)) := by
  rw [← hp.cost_zero]
  exact (hp.cost_tendsto he hl (y := 0) (by constructor <;> norm_num)).congr'
    (he.mono fun _ hi => hi.cost_zero)

theorem Front.N_tendsto [l.IsCountablyGenerated] (hp : Front p)
    (he : ∀ᶠ i in l, Front (P i)) (hl : Tendsto P l (𝓝 p)) (x : ℝ) :
    Tendsto (fun i => frontN (P i) x) l (𝓝 (frontN p x)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually he)
  have hs : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  obtain ⟨φ,hφ,hv⟩ := density_subsequence (hl.comp (hu.comp hs))
  have ht (n : ℕ) : Front (P (u (φ n+N))) := hN _ (Nat.le_add_left _ _)
  refine ⟨fun n => φ n+N,tendsto_of_monotone_ae hp.diff.continuous
    (fun n => (ht n).inc.monotone) ?_ x⟩
  filter_upwards [hp.version,hv,ae_all_iff.mpr fun n => (ht n).version] with z hz hz' hz''
  simp_rw [hz,hz'']
  exact hz'

theorem Front.Q_tendsto [l.IsCountablyGenerated] (hp : Front p)
    (he : ∀ᶠ i in l, Front (P i)) (hl : Tendsto P l (𝓝 p))
    (hy : y ∈ openLevels) (hz : Tendsto z l (𝓝 y)) :
    Tendsto (fun i => frontQ (P i) (z i)) l (𝓝 (frontQ p y)) := by
  have hu (x : ℝ) : Tendsto (fun i => frontLevel (P i) x) l (𝓝 (frontLevel p x)) :=
    ((hp.N_tendsto he hl _).const_mul 2).sub_const 1
  have hv := hz.eventually (isOpen_Ioo.mem_nhds hy)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hm := hp.level_inc ha
    rw [hp.level_Q hy] at hm
    filter_upwards [he,hv,(hu a).eventually_lt hz hm] with i hi hy' hi'
    exact hi.level_inc.lt_iff_lt.mp (hi'.trans_eq (hi.level_Q hy').symm)
  intro b hb
  have hm := hp.level_inc hb
  rw [hp.level_Q hy] at hm
  filter_upwards [he,hv,hz.eventually_lt (hu b) hm] with i hi hy' hi'
  exact hi.level_inc.lt_iff_lt.mp ((hi.level_Q hy').trans_lt hi')

theorem section_coord_cont (i : Option (↥openLevels ⊕ ↥levels)) :
    ContinuousOn (fun p => sectionCoord p i) (leftSection d M C ρ) := by
  intro p hp
  change SectionData M C ρ p at hp
  have hl : Tendsto (fun q => q) (𝓝[leftSection d M C ρ] p) (𝓝 p) := nhdsWithin_le_nhds
  have he : ∀ᶠ q in 𝓝[leftSection d M C ρ] p, Front q :=
    Eventually.mono self_mem_nhdsWithin fun _ hq => SectionData.front hq
  have hr := hp.front.R_tendsto he hl
  rcases i with _|⟨y|y⟩
  · exact (continuous_observe d).continuousWithinAt
  · exact (hp.front.Q_tendsto he hl y.property tendsto_const_nhds).sub (hr.mul_const _)
  exact (hp.front.cost_tendsto he hl (levels_open y.property)).sub (hr.mul_const (B y))

end PeriodicFronts

