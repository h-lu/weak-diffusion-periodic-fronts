module
public import Solutions.FrontRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear corrections for the sensor of an inverse mixture
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {a b c s : ℝ} {L : ℝ → ℝ}

theorem InverseFront.mix {Q W V U : ℝ → ℝ} (h : InverseFront Q V) (g : InverseFront W U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hc : 0 ≤ c) :
    InverseFront (fun y => a*Q y+b*W y+c*y) (fun y => a*V y+b*U y+c) where
  deriv := fun y hy =>
    (((h.deriv _ hy).const_mul a).fun_add ((g.deriv _ hy).const_mul b)).fun_add
      (((hasDerivAt_id' y).const_mul c).congr_deriv (mul_one c))
  cont := fun y hy =>
    ((continuousAt_const.mul (h.cont y hy)).add (continuousAt_const.mul (g.cont y hy))).add
      continuousAt_const
  pos := by
    intro y hy
    have h₁ := h.pos _ hy
    have h₂ := g.pos _ hy
    rcases ha.eq_or_lt with rfl|ha
    · have : 0 < b := by linarith
      positivity
    positivity
  inc := fun _ hx _ hy hxy => add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left (h.inc hx hy hxy) ha)
      (mul_le_mul_of_nonneg_left (g.inc hx hy hxy) hb)) _
  odd := fun y hy => by rw [h.odd _ hy,g.odd _ hy]; ring
  top := by
    refine tendsto_atTop.mpr fun z => ?_
    filter_upwards [h.top.eventually (eventually_ge_atTop z),g.top.eventually
      (eventually_ge_atTop z),Ioo_mem_nhdsLT zero_lt_one] with y hy hy' hz
    linarith only [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hy' hb,
      congrArg (· * z) hs,mul_nonneg hc hz.1.le]
  edge := by
    have ht : Tendsto (fun y : ℝ => (1-y)*y) (𝓝[<] 1) (𝓝 0) := by
      have hl : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using! (hl.const_sub 1).mul hl
    have he := ((h.edge.const_mul a).add (g.edge.const_mul b)).add (ht.const_mul c)
    simp only [mul_zero,add_zero] at he
    exact he.congr fun y => by ring

theorem correction_min (hs : 0 < s)
    (hl : ContinuousOn L levels) (ht : Tendsto L (𝓝[<] 1) (𝓝 s))
    (hn : ∀ y ∈ levels, 0 ≤ L y) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ y ∈ levels, c*B y ≤ L y) ∧ ∃ z ∈ levels, c*B z = L z := by
  let F (x : ℝ) := L x / B x
  have hF : ContinuousOn F levels := hl.div B_cont.continuousOn
    (fun _ hy => (B_pos (levels_open hy)).ne')
  have hb : Tendsto (fun x => F 0 * B x) (𝓝[<] 1) (𝓝 0) := by
    simpa only [show B 1 = 0 by norm_num [B],mul_zero] using
      (B_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.const_mul (F 0)
  obtain ⟨z,hz,hz'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb.eventually_lt ht hs)
  let l := max z 0
  have hl : l ∈ levels := ⟨le_max_right _ _,max_lt hz zero_lt_one⟩
  have hi : Icc 0 l ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hl.2⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.1) (hF.mono hi)
  refine ⟨F x,div_nonneg (hn _ (hi hx)) (B_pos (levels_open (hi hx))).le,?_,
    x,hi hx,div_mul_cancel₀ _ (B_pos (levels_open (hi hx))).ne'⟩
  intro y hy
  apply (le_div_iff₀ (B_pos (levels_open hy))).mp
  rcases le_or_gt y l with hy'|hy'
  · exact hm (show y ∈ Icc 0 l from ⟨hy.1,hy'⟩)
  have he : F 0 * B y < L y := hz' ⟨(le_max_left _ _).trans_lt hy',hy.2⟩
  exact (show F x ≤ F 0 from hm (left_mem_Icc.mpr hl.1)).trans
    ((lt_div_iff₀ (B_pos (levels_open hy))).mpr he).le

theorem correction_unique (hc : ∀ y ∈ levels, c*B y ≤ L y) (hc' : ∃ z ∈ levels, c*B z = L z)
    (hb : ∀ y ∈ levels, b*B y ≤ L y) (hb' : ∃ z ∈ levels, b*B z = L z) : c = b := by
  obtain ⟨x,hx,he⟩ := hc'
  obtain ⟨y,hy,he'⟩ := hb'
  exact le_antisymm
    (le_of_mul_le_mul_right ((hc _ hy).trans_eq he'.symm) (B_pos (levels_open hy)))
    (le_of_mul_le_mul_right ((hb _ hx).trans_eq he.symm) (B_pos (levels_open hx)))


theorem front_combination (hp : Front p) (hq : Front q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hu : floorS d < a*observe p+b*observe q) (E : ℝ) :
    ∃ r : D d, ∃ c : ℝ, 0 ≤ c ∧ Front r ∧ field r = E ∧
      observe r = a*observe p + b*observe q ∧
      (∀ y ∈ openLevels, frontQ r y = a*frontQ p y+b*frontQ q y+c*y) ∧
      (∀ y ∈ openLevels, frontV r y = a*frontV p y+b*frontV q y+c) ∧
      (∀ y ∈ levels, frontCost r y = a*frontCost p y+b*frontCost q y+c*B y) := by
  let P (y : ℝ) := a*frontCost p y+b*frontCost q y
  let s := a*observe p + b*observe q - floorS d
  let L (y : ℝ) := s + 2*(1-y)*|d| - P y
  have hd (y : ℝ) (hy : y ∈ levels) :
      HasDerivAt P (a*(-2*frontQ p y)+b*(-2*frontQ q y)) y :=
    ((hp.cost_deriv (levels_open hy)).const_mul a).fun_add
      ((hq.cost_deriv (levels_open hy)).const_mul b)
  have hP : Tendsto P (𝓝[<] 1) (𝓝 0) := by
    simpa using (hp.cost_limit.const_mul a).add (hq.cost_limit.const_mul b)
  have hl : ContinuousOn L levels :=
    (continuous_const.add ((continuous_const.mul (continuous_const.sub
      continuous_id')).mul continuous_const)).continuousOn.sub
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  have ht : Tendsto L (𝓝[<] 1) (𝓝 s) := by
    have h₀ : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ((((h₀.const_sub 1).const_mul 2).mul_const |d|).const_add s).sub hP
  have hn (y : ℝ) (hy : y ∈ levels) : 0 ≤ L y := by
    unfold L P s
    linarith only [mul_le_mul_of_nonneg_left (hp.sensor_cost hy) ha,
      mul_le_mul_of_nonneg_left (hq.sensor_cost hy) hb,
      congrArg (fun t => t*(floorS d-2*(1-y)*|d|)) hs]
  obtain ⟨c,hc,hh,z,hz,he⟩ := correction_min (sub_pos.mpr hu) hl ht hn
  have hmix := hp.inverseFront.mix hq.inverseFront ha hb hs hc
  let G (y : ℝ) := P y+c*B y
  have hG : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    simpa only [show B 1 = 0 by norm_num [B],mul_zero,add_zero] using
      hP.add ((B_cont.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.const_mul c)
  obtain ⟨r,hr,hE,hQ,hV,heq⟩ := hmix.realize
    (fun y hy => ((hd y hy).fun_add ((B_deriv y).const_mul c)).congr_deriv (by ring)) hG d E
  refine ⟨r,c,hc,hr,hE,?_,hQ,hV,heq⟩
  have hv := hh _ hr.z_mem
  have ht' := hr.sensor_cost hz
  have hr' := hr.sensor_eq
  rw [heq _ hz] at ht'
  rw [heq _ hr.z_mem] at hr'
  unfold L s at hv he
  linarith only [hv,ht',hr',he]

end PeriodicFronts

