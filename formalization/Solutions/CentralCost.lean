module
public import Solutions.StateFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic correction for the centre pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

def centralGap (p : X d) (y : ℝ) :=
  edgeCost (base p) y - stateR p * B y - 2*y^2*arcWeight y

theorem Invariant.central_cont (h : Invariant ε η K) :
    ContinuousOn (Function.uncurry (centralGap (d := d))) (K ×ˢ Icc 0 1) :=
  (h.edge_cont.sub ((h.stateR_cont.comp continuous_fst.continuousOn
    (fun _ (hz : _ ∈ K ×ˢ Icc (0:ℝ) 1) => hz.1)).mul (B_cont.comp continuous_snd).continuousOn)).sub
    ((continuous_const.mul (continuous_snd.pow 2)).mul
      (arcWeight_cont.comp continuous_snd)).continuousOn

theorem Front.central_curvature (hp : Front (base p)) (hy : y ∈ openLevels)
    (hm : IsLocalMax (centralGap p) y) :
    stateR p - 2*arcWeight y + 4*y^2/arcWeight y + y^2/(arcWeight y)^3 ≤
      frontV (base p) y := by
  let g (z : ℝ) := -2*frontQ (base p) z-stateR p*(-2*z)-
    (4*z*arcWeight z+2*z^2*(-z/arcWeight z))
  have hd : ∀ᶠ z in 𝓝 y, HasDerivAt (centralGap p) (g z) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    refine ((((hp.cost_deriv hz).fun_sub ((B_deriv z).const_mul (stateR p))).fun_sub
      ((((hasDerivAt_id' z).fun_pow 2).const_mul 2).fun_mul
        (arcWeight_deriv hz))).congr_deriv (show _ = g z by dsimp [g]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    simp only [centralGap,edgeCost_apply _ hx]
  have he := (((hp.Q_deriv hy).const_mul (-2)).fun_sub
    (((hasDerivAt_id' y).const_mul (-2)).const_mul (stateR p))).fun_sub
      ((((hasDerivAt_id' y).const_mul 4).fun_mul (arcWeight_deriv hy)).fun_add
       ((((hasDerivAt_id' y).fun_pow 2).const_mul 2).fun_mul (arcWeight_second hy)))
  have hh := (spatial_max_sign hm hd he).2
  dsimp at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem central_arithmetic {w v r : ℝ} (hw : 0 < w) (he : w^2 = B y)
    (hr : r ≤ 4) (hv : r-2*w+4*y^2/w+y^2/w^3 ≤ v) :
    r-2*w ≤ B y * v := by
  have h₁ : 0 ≤ 6*w+1/w-r := by
    rw [← mul_nonneg_iff_of_pos_right hw]
    field_simp
    nlinarith only [sq_nonneg (2*w-1),mul_le_mul_of_nonneg_right hr hw.le,sq_nonneg w]
  have h₂ : B y*(r-2*w+4*y^2/w+y^2/w^3) = r-2*w+y^2*(6*w+1/w-r) := by
    rw [← he]
    unfold B at he
    field_simp
    linear_combination (w*r-2*w^2) * he
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg y) h₁)).trans
    (h₂.ge.trans (mul_le_mul_of_nonneg_left hv (he ▸ sq_nonneg w)))


theorem FullProfile.central_time (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => centralGap (Y s) y)
      (2*ε*(stateP (Y t) y - B y*stateP (Y t) 0)) t := by
  refine ((((h.cost_deriv hc hε hη t hy).fun_sub
    ((h.radius_deriv hc hε hη t).mul_const (B y))).sub_const
      (2*y^2*arcWeight y)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => by
    simp only [centralGap,edgeCost_apply _ hy,Function.comp_apply,(h.front s).state_cost]

theorem Invariant.central_gap (h : Invariant ε η K) (hr : ∀ q ∈ K, stateR q ≤ 4)
    (hp : p ∈ K) (hy : y ∈ levels) : centralGap p y ≤ 0 := by
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,hm⟩ := (h.compact.prod isCompact_Icc).exists_isMaxOn
    ⟨(p,y),hp,Ico_subset_Icc_self hy⟩ h.central_cont
  change z ∈ Icc (0:ℝ) 1 at hz
  apply le_trans (hm (show (p,y) ∈ K ×ˢ Icc (0:ℝ) 1 from ⟨hp,Ico_subset_Icc_self hy⟩))
  change centralGap q z ≤ 0
  rcases hz.1.eq_or_lt with he|hl
  · simp [← he,centralGap,B,edgeCost,(h.front hq).cost_zero,(h.front hq).radius_eq]
  rcases hz.2.eq_or_lt with he|hu
  · simp [he,centralGap,B,edgeCost,arcWeight]
  have hz' : z ∈ openLevels := levels_open ⟨hl.le,hu⟩
  have hms : IsLocalMax (centralGap q) z := by
    filter_upwards [Icc_mem_nhds hl hu] with x hx
    exact hm (show (q,x) ∈ K ×ˢ Icc (0:ℝ) 1 from ⟨hq,hx⟩)
  have hv := central_arithmetic (arcWeight_pos hz') (arcWeight_sq hz') (hr _ hq)
    ((h.front hq).central_curvature hz' hms)
  obtain ⟨Y,n,hc,hn,rfl⟩ := h.traj hq
  have hmt : IsLocalMax (fun s => centralGap (Y s) z) 0 :=
    Eventually.of_forall fun s => hm (show (Y s,z) ∈ K ×ˢ Icc (0:ℝ) 1 from ⟨(hc.2 s).1,hz⟩)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp (hmt.hasDerivAt_eq_zero
    (hn.central_time hc.1 h.visc h.relax 0 hz'))).resolve_left (by have := h.visc; positivity))
  have hf := hn.front 0
  rw [stateP_eq _ hz',stateP_eq _ (levels_open zero_level),stateV_front,← mul_div_assoc,
    mul_one,div_eq_div_iff (hf.V_pos _).ne' (hf.V_pos _).ne',one_mul] at he
  rw [← he,hf.radius_eq] at hv
  rw [centralGap,edgeCost_apply _ hz',hf.radius_eq,B]
  linarith only [hf.cost_quadratic ⟨hl.le,hu⟩,mul_le_mul_of_nonneg_right hv (sq_nonneg z)]


theorem Front.Q_upper {q : D d} (hp : Front q) (hy : y ∈ levels) :
    frontQ q y ≤ frontV q y * y := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,hp.Q_zero,mul_zero]
  have hi : Icc 0 y ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  have hr := rate_upper (H := frontV q y) h
    (f := frontQ q) (fun _ hx => (hp.Q_cont (levels_open (hi hx))).continuousWithinAt)
    (fun x hx => ⟨_,hp.Q_deriv (levels_open (hi (Ioo_subset_Icc_self hx))),
      hp.V_inc (hi (Ioo_subset_Icc_self hx)) hy hx.2.le⟩)
  simpa only [hp.Q_zero,sub_zero] using hr

theorem Front.cost_quadratic_lower {q : D d} (hp : Front q) (hy : y ∈ levels) :
    frontR q ≤ frontCost q y + frontV q y * y^2 := by
  rcases hy.1.eq_or_lt with h|h
  · simp [← h,hp.cost_zero]
  let f (z : ℝ) := frontCost q z + frontV q y * z^2
  have hi : Icc 0 y ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  have hf (z : ℝ) (hz : z ∈ levels) : HasDerivAt f
      (-2*frontQ q z+frontV q y*(2*z)) z :=
    ((hp.cost_deriv (levels_open hz)).fun_add
      (((hasDerivAt_id' z).fun_pow 2).const_mul (frontV q y))).congr_deriv (by ring)
  have hh := rate_lower h (H := 0) (f := f)
    (fun _ hx => (hf _ (hi hx)).continuousAt.continuousWithinAt)
    (fun z hz => ⟨_,hf z (hi (Ioo_subset_Icc_self hz)),by
      have hi' := hi (Ioo_subset_Icc_self hz)
      linarith only [(hp.Q_upper hi').trans (mul_le_mul_of_nonneg_right
        (hp.V_inc hi' hy hz.2.le) hz.1.le)]⟩)
  simpa [f,hp.cost_zero] using hh

theorem Invariant.centre_lower (h : Invariant ε η K) (hr : ∀ q ∈ K, stateR q ≤ 4)
    (hp : p ∈ K) : stateR p - 2 ≤ stateV p 0 := by
  have hf := h.front hp
  rw [stateV_front]
  apply ge_of_tendsto ((hf.V_cont (levels_open zero_level)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with z hz
  have hz' : z ∈ levels := Ioo_subset_Ico_self hz
  have hg := h.central_gap hr hp hz'
  rw [centralGap,edgeCost_apply _ (levels_open hz'),B,hf.radius_eq] at hg
  rw [hf.radius_eq]
  apply le_of_mul_le_mul_right _ (pow_pos hz.1 2)
  linarith only [hf.cost_quadratic_lower hz',hg,mul_le_mul_of_nonneg_left
    (arcWeight_le z) (sq_nonneg z)]

end PeriodicFronts
