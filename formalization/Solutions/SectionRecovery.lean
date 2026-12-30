module
public import Solutions.SectionContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of physical convergence from the normalized inverse coordinates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {P : ι → D d} {M C ρ c z : ℝ}

theorem Front.level_tendsto_of_Q (hp : Front p) (he : ∀ᶠ i in l, Front (P i))
    (hq : ∀ y ∈ openLevels, Tendsto (fun i => frontQ (P i) y) l (𝓝 (frontQ p y))) (x : ℝ) :
    Tendsto (fun i => frontLevel (P i) x) l (𝓝 (frontLevel p x)) := by
  have hx := hp.level_mem x
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt ha hx.1)
    have h : y ∈ openLevels := ⟨(le_max_right _ _).trans_lt hy,hy'.trans hx.2⟩
    have hh := hp.Q_inc h hx hy'
    rw [hp.Q_level] at hh
    filter_upwards [he,(hq _ h).eventually_lt_const hh] with i hi hi'
    exact ((le_max_left _ _).trans_lt hy).trans
      ((hi.level_Q h).symm.trans_lt (hi.level_inc hi'))
  intro b hb
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hb hx.2)
  have h : y ∈ openLevels := ⟨hx.1.trans hy,hy'.trans_le (min_le_right _ _)⟩
  have hh := hp.Q_inc hx h hy
  rw [hp.Q_level] at hh
  filter_upwards [he,(hq _ h).eventually_const_lt hh] with i hi hi'
  exact ((hi.level_inc hi').trans_eq (hi.level_Q h)).trans (hy'.trans_le (min_le_left _ _))

theorem Front.excess_version (hp : Front p) :
    (p.val.fst : ℝ → ℝ) =ᵐ[volume] fun z => frontN p z - step z := by
  filter_upwards [hp.version] with z hz
  simp [hz,density]

theorem Front.physical_tendsto [l.IsCountablyGenerated] (hp : Front p)
    (he : ∀ᶠ i in l, Front (P i))
    (hq : ∀ y ∈ openLevels, Tendsto (fun i => frontQ (P i) y) l (𝓝 (frontQ p y)))
    (hs : Tendsto (fun i => observe (P i)) l (𝓝 (observe p)))
    (hE : Tendsto (fun i => field (P i)) l (𝓝 (field p))) :
    Tendsto P l (𝓝 p) := by
  have hn : Tendsto (fun i => ‖(P i).val.fst‖) l (𝓝 ‖p.val.fst‖) := by
    simp_rw [norm_excess]
    exact (hs.div_const 2).add_const _
  have hN (x : ℝ) : Tendsto (fun i => frontN (P i) x) l (𝓝 (frontN p x)) := by
    have h := ((hp.level_tendsto_of_Q he hq (x-d)).add_const 1).div_const 2
    simpa only [frontLevel,add_sub_cancel,sub_add_cancel,mul_div_cancel_left₀ _ (by norm_num :
      (2:ℝ) ≠ 0)] using h
  have hl := l1_scheffe hp.excess_version (V := fun i z => frontN (P i) z - step z)
    (he.mono fun _ hi => hi.excess_version) (Eventually.of_forall fun x =>
      (hN x).sub_const _) hn
  have ha := (tendsto_iff_dist_tendsto_zero.mp hl).add (tendsto_iff_dist_tendsto_zero.mp hE)
  rw [zero_add] at ha
  exact tendsto_iff_dist_tendsto_zero.mpr (ha.congr fun i => by
    rw [Subtype.dist_eq,ambient_dist,Real.dist_eq (field (P i))]; rfl)


/-- A supporting line at arbitrary y bounds the error at the active sensor. -/
theorem Front.sensor_line (hp : Front p) (y : ℝ) :
    observe p - floorS d + 2*(1-frontZ p)*|d| ≤
      frontCost p y + 2*(y-frontZ p)*frontQ p y := by
  have h := hp.cost_le (levels_open hp.z_mem) (frontQ p y)
  have e := hp.sensor_eq
  rw [frontCost]
  linarith only [h,e]

theorem Front.correction_zero [l.NeBot] (hp : Front p)
    (he : ∀ᶠ i in l, Front (P i)) (hz : z ∈ levels)
    (hs : Tendsto (fun i => observe (P i)) l (𝓝 (observe p)))
    (ht : Tendsto (fun i => frontZ (P i)) l (𝓝 z))
    (hq : ∀ y ∈ openLevels, Tendsto (fun i => frontQ (P i) y) l (𝓝 (frontQ p y + c*y)))
    (hc : ∀ y ∈ levels, Tendsto (fun i => frontCost (P i) y) l (𝓝 (frontCost p y + c*B y))) :
    c = 0 := by
  have h₁ := le_of_tendsto_of_tendsto
    ((hc _ hp.z_mem).sub_const (2*(1-frontZ p)*|d|)) (hs.sub_const (floorS d))
    (he.mono fun i hi => hi.sensor_cost hp.z_mem)
  have h₂ := le_of_tendsto_of_tendsto
    ((hs.sub_const (floorS d)).add (((ht.const_sub 1).const_mul 2).mul_const |d|))
    ((hc _ hz).add (((ht.const_sub z).const_mul 2).mul (hq _ (levels_open hz))))
    (he.mono fun i hi => hi.sensor_line z)
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (B_pos (levels_open hp.z_mem))
    linarith only [h₁,hp.sensor_eq]
  apply le_of_mul_le_mul_right _ (B_pos (levels_open hz))
  linarith only [h₂,hp.sensor_cost hz]


theorem SectionData.z_gap (hp : SectionData M C ρ p) :
    sHigh-ρ-floorS d ≤ (sHigh+ρ+4*|d|+C)*arcWeight (frontZ p) := by
  have hu := hp.front.cost_bound hp.wall
    (hp.front.R_bound.trans (add_le_add_left hp.sensor.2 (4*|d|))) hp.front.z_mem
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sub_nonneg.mpr hp.front.z_mem.2.le)) (abs_nonneg d)
  linarith only [hu,hp.sensor.1,hp.front.sensor_eq,hn]

theorem section_coordinates (hu : floorS d < sHigh-ρ) :
    SectionCoordinates (leftSection d M C ρ) sectionCoord := by
  refine ⟨section_convex hu,section_coord_cont,?_⟩
  intro p hp u he hv
  change SectionData M C ρ p at hp
  apply tendsto_of_subseq_tendsto
  intro a ha
  let H := sHigh+ρ+4*|d|
  have hm : ∀ᶠ i in atTop, (frontR (u (a i)),frontZ (u (a i))) ∈ Icc 0 H ×ˢ Icc (0:ℝ) 1 := by
    filter_upwards [ha.eventually he] with i hi
    change SectionData M C ρ (u (a i)) at hi
    exact ⟨⟨hi.front.tail_nn _,hi.front.R_bound.trans (add_le_add_left hi.sensor.2 _)⟩,
      Ico_subset_Icc_self hi.front.z_mem⟩
  obtain ⟨⟨r,z⟩,hz,φ,hφ,hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hm.frequently
  let P := fun n => u (a (φ n))
  have hr : Tendsto (fun i => frontR (P i)) atTop (𝓝 r) := (continuous_fst.tendsto _).comp hl
  have ht : Tendsto (fun i => frontZ (P i)) atTop (𝓝 z) := (continuous_snd.tendsto _).comp hl
  have hk := ha.comp hφ.tendsto_atTop
  have hh : ∀ᶠ i in atTop, SectionData M C ρ (P i) := hk.eventually he
  have hf := hh.mono fun _ hi => hi.front
  have hs : Tendsto (fun i => observe (P i)) atTop (𝓝 (observe p)) := (hv none).comp hk
  have hz' : z ∈ levels := by
    have ht' := ((arcWeight_cont.tendsto _).comp ht).const_mul (H+C)
    have h := ge_of_tendsto ht' (hh.mono fun _ hi => hi.z_gap)
    refine ⟨hz.2.1,hz.2.2.lt_of_ne fun he => ?_⟩
    change z = 1 at he
    rw [he,show arcWeight 1 = 0 by norm_num [arcWeight,B],mul_zero] at h
    exact (sub_pos.mpr hu).not_ge h
  let c := r - frontR p
  have hq (y : ℝ) (hy : y ∈ openLevels) :
      Tendsto (fun i => frontQ (P i) y) atTop (𝓝 (frontQ p y+c*y)) := by
    have h := ((hv (some (.inl ⟨y,hy⟩))).comp hk).add (hr.mul_const y)
    rw [sectionCoord,show frontQ p y - frontR p*y+r*y = frontQ p y+c*y by unfold c;ring] at h
    exact h.congr fun i => sub_add_cancel _ _
  have hc (y : ℝ) (hy : y ∈ levels) :
      Tendsto (fun i => frontCost (P i) y) atTop (𝓝 (frontCost p y+c*B y)) := by
    have h := ((hv (some (.inr ⟨y,hy⟩))).comp hk).add (hr.mul_const (B y))
    rw [sectionCoord,show frontCost p y-frontR p*B y+r*B y = frontCost p y+c*B y by
      unfold c;ring] at h
    exact h.congr fun i => sub_add_cancel _ _
  have h₀ := hp.front.correction_zero hf hz' hs ht hq hc
  refine ⟨φ,hp.front.physical_tendsto hf ?_ hs ?_⟩
  · intro y hy
    simpa only [h₀,zero_mul,add_zero] using hq y hy
  exact tendsto_const_nhds.congr' (hh.mono fun _ hi => hp.electric.trans hi.electric.symm)

end PeriodicFronts

