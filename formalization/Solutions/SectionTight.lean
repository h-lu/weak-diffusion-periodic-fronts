module
public import Solutions.ReturnSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform tightness at the return section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {M C ρ r : ℝ}

theorem Front.far_eq (hp : Front p) (hr : 0 < r) :
    farMass p r = frontTail p (d+r)/4 + frontTail p (r-d)/4 := by
  have hs : (Icc (-r) r)ᶜ = Iio (-r) ∪ Ioi r := by
    ext z
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi]
    exact not_and_or.trans (or_congr not_le not_le)
  have hd : Disjoint (Iio (-r)) (Ioi r) :=
    disjoint_left.mpr fun _ hz hz' => (lt_asymm (hz'.trans hz) (neg_lt_self hr))
  let g (z : ℝ) := |frontN p z-step z|
  have he : g =ᵐ[volume] fun z => |density p z-step z| :=
    hp.version.mono fun _ hz => congrArg abs (congrArg (· - _) hz)
  have hi : Integrable g := (excess_integrable p).abs.congr he.symm
  rw [farMass,← integral_congr_ae (ae_restrict_of_ae he),hs,setIntegral_union hd
    measurableSet_Ioi hi.integrableOn hi.integrableOn,← integral_Iic_eq_integral_Iio]
  congr 1
  · have hl : Tendsto (fun x : ℝ => d-x) atBot atTop := tendsto_atTop.mpr
      fun z => (eventually_le_atBot (d-z)).mono fun x hx => le_sub_comm.mp hx
    have ht := (hp.tail_limit.comp hl).div_const 4
    rw [zero_div] at ht
    refine (integral_Iic_of_hasDerivAt_of_tendsto' ?_ hi.integrableOn ht).trans
      (by rw [Function.comp_apply,sub_neg_eq_add,sub_zero])
    intro x hx
    apply (((hp.tail_deriv _).comp_const_sub d x).div_const 4).congr_deriv
    unfold g
    rw [sub_sub_cancel,step,ite_eq_right (not_lt.mpr (hx.trans (neg_nonpos.mpr hr.le))),
      sub_zero,abs_of_pos (hp.interior x).1]
    ring
  · have hl : Tendsto (fun x : ℝ => x-d) atTop atTop := tendsto_atTop.mpr
      fun z => (eventually_ge_atTop (z+d)).mono fun x hx => le_sub_iff_add_le.mpr hx
    have ht := (hp.tail_limit.comp hl).neg.div_const 4
    rw [neg_zero,zero_div] at ht
    refine (integral_Ioi_of_hasDerivAt_of_tendsto' ?_ hi.integrableOn ht).trans
      (by rw [Function.comp_apply,zero_sub,neg_div,neg_neg])
    intro x hx
    apply (((hp.tail_deriv _).comp_sub_const x d).neg.div_const 4).congr_deriv
    unfold g
    rw [hp.reflect,add_sub_cancel,step,ite_eq_left (hr.trans_le hx),
      abs_of_neg (sub_neg.mpr (hp.interior x).2)]
    ring

theorem Front.tail_cost (hp : Front p) (hy : y ∈ levels)
    (hx : frontR p / (2*(1-y)) ≤ x) : frontTail p x ≤ frontCost p y := by
  have hl := hp.cost_lower y
  have hh := hp.cost_upper (levels_open hy)
  have hq : frontQ p y ≤ frontR p / (2*(1-y)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hy.2)),mul_comm]
    exact hl.trans hh
  exact (hp.tail_anti (hq.trans hx)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hy.2.le)) (hp.Q_nn hy)))

theorem section_tight (d M C ρ : ℝ) : TightD (leftSection d M C ρ) := by
  intro δ hδ
  let H := sHigh+ρ+4*|d|
  have ht := (arcWeight_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.const_mul (H+C)
  rw [show arcWeight 1 = 0 by norm_num [arcWeight,B],mul_zero] at ht
  obtain ⟨y,hy,hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one).and (ht.eventually_lt_const hδ)).exists
  have hy₀ : y ∈ levels := Ioo_subset_Ico_self hy
  let r := |H/(2*(1-y))|+|d|+1
  refine ⟨r,by unfold r; positivity,?_⟩
  intro p hp
  change SectionData M C ρ p at hp
  have hh : frontR p ≤ H := hp.front.R_bound.trans (add_le_add_left hp.sensor.2 _)
  have hc := (hp.front.cost_bound hp.wall hh hy₀).trans_lt hy'
  have hq := (div_le_div_of_nonneg_right hh
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hy.2.le))).trans (le_abs_self _)
  rw [hp.front.far_eq (by unfold r; positivity)]
  have hl := hp.front.tail_cost hy₀ (x := d+r) (by unfold r; linarith only [hq,neg_le_abs d])
  have hr := hp.front.tail_cost hy₀ (x := r-d) (by unfold r; linarith only [hq,le_abs_self d])
  linarith only [hl,hr,hc,hδ]

theorem section_compact (d C ρ : ℝ) (hM : 0 < M) :
    IsCompact (closure (leftSection d M C ρ)) := by
  refine (section_tight d M C ρ).compact (M := |jMinus|) ?_ hM.le ?_
  · intro p hp
    exact le_of_eq (congrArg abs (SectionData.electric hp))
  intro p hp
  change SectionData M C ρ p at hp
  exact ⟨frontN p,hp.front.version,fun x => Ioo_subset_Icc_self (hp.front.interior x),hp.lip hM⟩

end PeriodicFronts

