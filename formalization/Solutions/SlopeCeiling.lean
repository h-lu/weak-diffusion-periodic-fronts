module
public import Solutions.PressureWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The inverse-slope ceiling on a compact set of complete trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η l y H : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p : X d}

def wallValue (l : ℝ) (p : X d) (y : ℝ) :=
  (l^2-y^2) * (stateV p y - stateR p)

theorem wall_interval (hl : l < 1) : Icc (-l) l ⊆ openLevels :=
  fun _ hz => ⟨(neg_lt_neg hl).trans_le hz.1,hz.2.trans_lt hl⟩

theorem FullProfile.wall_value (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    wallValue l (Y t) y = (l^2-y^2)*centered (quantile d n) t y := by
  rw [wallValue,h.stateV_eq t hy,h.stateR_eq,centered]

theorem FullProfile.wall_identity (h : FullProfile ε Y n) (t l C : ℝ) (hy : y ∈ openLevels) :
    pressureWall l C (shift (quantile d n) t) (inverseSlope (quantile d n) t) y =
      (wallValue l (Y t) y - C) * inverseSlope (quantile d n) t y := by
  have hv := h.slope_pos t hy
  rw [h.wall_value t hy,centered,pressureWall,inverseSlope]
  field_simp
  ring

theorem FullProfile.wall_test (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (hl : l < 1) (hy : y ∈ Ioo (-l) l)
    (ht : IsLocalMax (fun t => wallValue l (Y t) y) 0)
    (hs : IsLocalMax (wallValue l (Y 0)) y) :
    wallValue l (Y 0) y ≤ 4 * stateR (Y 0) := by
  by_contra! he
  rw [h.stateR_eq] at he
  have hy' := wall_interval hl (Ioo_subset_Icc_self hy)
  have hu : y^2 < l^2 := by linarith only [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy.1)]
  have hw : y^2 ≤ 1 := by
    linarith only [mul_pos (sub_pos.mpr hy'.2) (sub_pos.mpr hy'.1)]
  let Q := quantile d n
  have hp (z : ℝ) (hz : z ∈ openLevels) : 0 < inverseSlope Q 0 z :=
    one_div_pos.mpr (h.slope_pos 0 hz)
  have hm : IsLocalMax (pressureWall l (wallValue l (Y 0) y) (shift Q 0)
      (inverseSlope Q 0)) y := by
    have hh : ∀ᶠ z in 𝓝 y, wallValue l (Y 0) z ≤ wallValue l (Y 0) y := hs
    apply Filter.Eventually.mono (hh.and (isOpen_Ioo.mem_nhds hy'))
    intro z hz
    change pressureWall _ _ (shift (quantile d n) 0) _ z ≤ _
    rw [h.wall_identity _ _ _ hz.2,h.wall_identity _ _ _ hy',sub_self,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.1) (hp _ hz.2).le
  have hn := pressure_contact (hp _ hy') (h.pressure_smooth 0 hy') (h.shift_pos 0)
    (h.centre_pressure 0) he hu hw hm
  have hr : HasDerivAt (shift Q) (F (electric Y 0) + 2*ε*inverseSlope Q 0 0) 0 := by
    unfold Q
    rw [h.shift_eq]
    exact h.centre_rate hc hε hη 0
  have hd := ((h.slope_time 0 hy').fun_sub hr).const_mul (l^2-y^2)
  have hh := ht.hasDerivAt_eq_zero (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t => h.wall_value _ hy'))
  have ha := (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hu).ne'
  apply hn
  apply mul_left_cancel₀ hε.ne'
  unfold Q at *
  linarith only [ha]

theorem Invariant.wall_bound (h : Invariant ε η K) (hH : ∀ q ∈ K, stateR q ≤ H)
    (hl : l < 1) (hp : p ∈ K) (hy : y ∈ Icc (-l) l) : wallValue l p y ≤ 4*H := by
  have hc : ContinuousOn (Function.uncurry (wallValue l)) (K ×ˢ Icc (-l) l) :=
    (continuousOn_const.sub (continuous_snd.pow 2).continuousOn).mul
      ((h.stateV_cont.mono (prod_mono Subset.rfl (wall_interval hl))).sub
        (h.stateR_cont.comp continuous_fst.continuousOn (fun _ hz => hz.1)))
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,hm⟩ := (h.compact.prod isCompact_Icc).exists_isMaxOn
    ⟨(p,y),hp,hy⟩ hc
  refine (show wallValue l p y ≤ wallValue l q z from hm (show (p,y) ∈ K ×ˢ Icc (-l) l
    from ⟨hp,hy⟩)).trans ?_
  obtain ⟨Y,n,hc',hn,rfl⟩ := h.traj hq
  have hr : 0 < H := lt_of_lt_of_le (by rw [hn.stateR_eq]; exact hn.shift_pos 0) (hH _ hq)
  change z ∈ Icc (-l) l at hz
  rcases hz.1.eq_or_lt with he|hl'
  · rw [← he,wallValue,neg_sq,sub_self,zero_mul]
    positivity
  rcases hz.2.eq_or_lt with he|hu
  · rw [he,wallValue,sub_self,zero_mul]
    positivity
  refine (hn.wall_test hc'.1 h.visc h.relax hl ⟨hl',hu⟩ ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (hH _ hq) (by norm_num))
  · exact Eventually.of_forall fun t => hm (show (Y t,z) ∈ K ×ˢ Icc (-l) l from
      ⟨(hc'.2 t).1,hz⟩)
  exact (show ∀ᶠ x in 𝓝 z, x ∈ Icc (-l) l from Icc_mem_nhds hl' hu).mono
    fun x hx => hm (show (Y 0,x) ∈ K ×ˢ Icc (-l) l from ⟨hq,hx⟩)

theorem B_pos (hy : y ∈ openLevels) : 0 < B y := by
  unfold B
  linarith only [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy.1)]

theorem Invariant.ceiling (h : Invariant ε η K) (hH : ∀ q ∈ K, stateR q ≤ H)
    (hp : p ∈ K) (hy : y ∈ openLevels) :
    B y * (stateV p y - stateR p) ≤ 4*H := by
  have hc : Continuous (fun l => wallValue l p y) :=
    ((continuous_id'.pow 2).sub continuous_const).mul continuous_const
  have hh : wallValue 1 p y ≤ 4*H := by
    refine le_of_tendsto ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT hy.2,Ioo_mem_nhdsLT (show -y < 1 by linarith [hy.1])]
      with l hl hl'
    exact h.wall_bound hH hl.2 hp ⟨by linarith [hl'.1],hl.1.le⟩
  simpa [wallValue,B] using hh

theorem Invariant.weighted_slope_bound (h : Invariant ε η K) (hH : ∀ q ∈ K, stateR q ≤ H)
    (hp : p ∈ K) (hy : y ∈ openLevels) : B y * stateV p y ≤ 5*H := by
  have he := h.ceiling hH hp hy
  have hr : 0 < stateR p := by
    obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
    rw [hn.stateR_eq]
    exact hn.shift_pos 0
  have hv : B y * stateR p ≤ stateR p := mul_le_of_le_one_left hr.le
    (sub_le_self _ (sq_nonneg _))
  linarith only [he,hv,hH _ hp]

end PeriodicFronts
