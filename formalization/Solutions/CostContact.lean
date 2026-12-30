module
public import Solutions.ForwardMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Curvature of the tail barrier and closure at the vacuum level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {C H : ℝ} {P : ℝ → D d}

def edgeCost (p : D d) (y : ℝ) := if y = 1 then 0 else frontCost p y

theorem edgeCost_apply (p : D d) (hy : y ∈ openLevels) :
    edgeCost p y = frontCost p y := ite_eq_right hy.2.ne

theorem Front.edge_cont (hp : Front p) : ContinuousOn (edgeCost p) (Icc 0 1) := by
  intro y hy
  rcases hy.2.eq_or_lt with he|he
  · subst y
    apply ContinuousWithinAt.mono (t := Iic 1) _ Icc_subset_Iic_self
    rw [← continuousWithinAt_Iio_iff_Iic,ContinuousWithinAt,
      show edgeCost p 1 = 0 by simp [edgeCost]]
    exact hp.cost_limit.congr' (Eventually.mono self_mem_nhdsWithin fun _ hx =>
      (ite_eq_right (ne_of_lt hx)).symm)
  have hi := levels_open ⟨hy.1,he⟩
  refine ((hp.cost_deriv hi).continuousAt.congr ?_).continuousWithinAt
  filter_upwards [isOpen_Ioo.mem_nhds hi] with z hz
  exact (edgeCost_apply p hz).symm

theorem Front.edge_dist (hp : Front p) (hq : Front q) (hy : y ∈ Icc (0:ℝ) 1) :
    dist (edgeCost p y) (edgeCost q y) ≤ 8*dist p q := by
  rcases hy.2.eq_or_lt with he|he
  · subst y
    simp [edgeCost,dist_nonneg]
  have hy' := levels_open ⟨hy.1,he⟩
  rw [Real.dist_eq,edgeCost_apply p hy',edgeCost_apply q hy']
  exact hp.cost_dist hq hy'

theorem Forward.edge_cont (h : Forward ε η P) :
    ContinuousOn (fun z : ℝ × ℝ => edgeCost (P z.1) z.2) (univ ×ˢ Icc 0 1) := by
  rintro ⟨t,y⟩ hy
  have hc := (h.front t).edge_cont y hy.2
  have hv := hc.comp (x := (t,y)) (s := univ ×ˢ Icc (0:ℝ) 1) continuousAt_snd.continuousWithinAt
    (fun _ hz => hz.2)
  have ht := ((tendsto_iff_dist_tendsto_zero.mp ((h.cont.comp continuous_fst).tendsto
    (t,y))).const_mul 8).mono_left (nhdsWithin_le_nhds (s := univ ×ˢ Icc (0:ℝ) 1))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_dist hv (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [dist_comm]
  exact (h.front z.1).edge_dist (h.front t) hz.2

theorem Front.centre_le (hp : Front p) : frontV p 0 ≤ 2*frontR p := by
  have h₁ : (1/2:ℝ) ∈ levels := by constructor <;> norm_num
  have hi : Icc 0 (1/2:ℝ) ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt h₁.2⟩
  have hr := rate_lower (H := frontV p 0) (by norm_num : (0:ℝ)<1/2)
    (f := frontQ p) (fun _ hx => (hp.Q_cont (levels_open (hi hx))).continuousWithinAt)
    (fun x hx => ⟨_,hp.Q_deriv (levels_open (hi (Ioo_subset_Icc_self hx))),
      hp.V_inc zero_level (hi (Ioo_subset_Icc_self hx)) hx.1.le⟩)
  rw [hp.Q_zero] at hr
  linarith only [hr,hp.cost_lower (1/2),hp.cost_upper (levels_open h₁)]

def costGapAt (C : ℝ) (p : D d) (y : ℝ) :=
  edgeCost p y - frontR p * B y - C * arcWeight y

theorem Forward.gap_cont (h : Forward ε η P) (C : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => costGapAt C (P z.1) z.2) (univ ×ˢ Icc 0 1) := by
  have hr : Continuous (frontR ∘ P) := continuous_iff_continuousAt.mpr fun t =>
    (h.front t).R_tendsto (Eventually.of_forall h.front) (h.cont.tendsto _)
  exact (h.edge_cont.sub ((hr.comp continuous_fst).mul
    (B_cont.comp continuous_snd)).continuousOn).sub
    (continuous_const.mul (arcWeight_cont.comp continuous_snd)).continuousOn

theorem Front.cost_curvature (hp : Front p) (hy : y ∈ openLevels)
    (hm : IsLocalMax (costGapAt C p) y) :
    2*frontR p + C/(arcWeight y)^3 ≤ 2*frontV p y := by
  let g (z : ℝ) := -2*frontQ p z-frontR p*(-2*z)-C*(-z/arcWeight z)
  have hd : ∀ᶠ z in 𝓝 y, HasDerivAt (costGapAt C p) (g z) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    refine (((hp.cost_deriv hz).fun_sub ((B_deriv z).const_mul (frontR p))).fun_sub
      ((arcWeight_deriv hz).const_mul C)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    simp only [costGapAt,edgeCost_apply p hx]
  have he := (((hp.Q_deriv hy).const_mul (-2)).fun_sub
    (((hasDerivAt_id' y).const_mul (-2)).const_mul (frontR p))).fun_sub
      ((arcWeight_second hy).const_mul C)
  have hh := (spatial_max_sign hm hd he).2
  rw [← mul_div_assoc,mul_neg_one,neg_div] at hh
  linarith only [hh]


theorem Front.cost_contact (hp : Front p) (hy : y ∈ openLevels)
    (hm : IsLocalMax (costGapAt C p) y) (hc : 4*frontR p < C) :
    1/frontV p y < B y * (1/frontV p 0) := by
  have hr := hp.cost_curvature hy hm
  have h₀ : 0 ≤ frontR p := hp.tail_nn 0
  have hv := (div_le_iff₀ (pow_pos (arcWeight_pos hy) 3)).mp
    (show C/(arcWeight y)^3 ≤ 2*frontV p y by linarith)
  have hw : (arcWeight y)^3 ≤ B y := by
    rw [pow_succ,arcWeight_sq hy]
    exact mul_le_of_le_one_right (B_pos hy).le (arcWeight_le y)
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (hp.V_pos _) (hp.V_pos _)]
  linarith only [hp.centre_le,hc,hv,mul_le_mul_of_nonneg_left hw (hp.V_pos y).le]

theorem Forward.gap_time (h : Forward ε η P) (ht : 0 < t) (hy : y ∈ openLevels) (C : ℝ) :
    HasDerivAt (fun s => costGapAt C (P s) y)
      (2*ε*(1/frontV (P t) y-B y*(1/frontV (P t) 0))) t := by
  refine ((((h.cost_time ht hy).fun_sub ((h.radius_time ht).mul_const (B y))).sub_const
    (C*arcWeight y)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => by simp only [costGapAt,edgeCost_apply _ hy,Function.comp_apply]

theorem Forward.cost_wall (h : Forward ε η P) (h₀ : CostWall (P 0) C)
    (ht : 0 ≤ t) (hc : ∀ s ∈ Icc 0 t, 4*frontR (P s) < C) :
    CostWall (P t) C := by
  intro z hz
  let G := fun p : ℝ × ℝ => costGapAt C (P p.1) p.2
  have hk : IsCompact (Icc 0 t ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hm⟩ := hk.exists_isMaxOn
    ⟨(t,z),right_mem_Icc.mpr ht,Ico_subset_Icc_self hz⟩ (f := G)
    ((h.gap_cont C).mono (prod_mono (subset_univ _) Subset.rfl))
  by_contra! ha
  have hg : 0 < costGapAt C (P s) y := by
    apply lt_of_lt_of_le _ (hm (show (t,z) ∈ Icc 0 t ×ˢ Icc (0:ℝ) 1 from
      ⟨right_mem_Icc.mpr ht,Ico_subset_Icc_self hz⟩))
    change 0 < costGapAt C (P t) z
    rw [costGapAt,edgeCost_apply _ (levels_open hz)]
    exact sub_pos.mpr ha
  have hy' : y ∈ levels := by
    refine ⟨hy.1,hy.2.lt_of_ne fun he => ?_⟩
    change y = 1 at he
    simp [he,costGapAt,edgeCost,arcWeight,B] at hg
  have ho := levels_open hy'
  have hs' : 0 < s := by
    refine hs.1.lt_of_ne fun he => ?_
    change 0 = s at he
    rw [← he,costGapAt,edgeCost_apply _ ho] at hg
    exact (h₀ _ hy').not_gt (sub_pos.mp hg)
  have hn : 0 < y := by
    refine hy'.1.lt_of_ne fun he => ?_
    rw [← he,costGapAt,edgeCost_apply _ (levels_open zero_level),(h.front s).cost_zero] at hg
    norm_num [B,arcWeight] at hg
    have hR : 0 ≤ frontR (P s) := (h.front s).tail_nn 0
    linarith only [hg,hR,hc s hs]
  have hm' : IsLocalMax (costGapAt C (P s)) y := by
    filter_upwards [Icc_mem_nhds hn hy'.2] with x hx
    exact hm (show (s,x) ∈ Icc 0 t ×ˢ Icc (0:ℝ) 1 from ⟨hs,hx⟩)
  have hv := (h.front s).cost_contact ho hm' (hc _ hs)
  have hh := deriv_left_sign hs' (h.gap_time hs' ho C).hasDerivWithinAt
    (fun r hr => hm (show (r,y) ∈ Icc 0 t ×ˢ Icc (0:ℝ) 1 from
      ⟨Icc_subset_Icc_right hs.2 hr,hy⟩))
  exact hh.not_gt (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.visc) (sub_neg.mpr hv))

end PeriodicFronts

