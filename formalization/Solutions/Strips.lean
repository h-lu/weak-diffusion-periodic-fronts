module
public import Solutions.HeatLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The heat equation on interior time strips

The hypotheses below are stated for scalar functions on the line. They will
be established both for the physical density and for the equation obtained
by differentiating its flux.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false

abbrev ST := ℝ → ℝ → ℝ
def spatialD (u : ST) (t : ℝ) := deriv (u t)

def UniformBound (u : ST) (a b C : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ C

structure OnStrips (u : ST) : Prop where
  cont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ (univ : Set ℝ))
  bounded : ∀ a b : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ UniformBound u a b C

def SpatialLip (u : ST) : Prop :=
  ∀ a b : ℝ, 0 < a → ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ Icc a b, ∀ x y : ℝ, |u t y - u t x| ≤ L * |y-x|

def FluxIncrements (u v : ST) : Prop :=
  ∀ a b : ℝ, 0 < a → ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ Icc a b, ∀ x y : ℝ, |v t y - v t x| ≤ L * (|u t y - u t x| + |y-x|)

def response (ε : ℝ) (v : ST) (s t x : ℝ) :=
  ∫ r in Ioo 0 t, sweep (kernelX ε (t-r)) (v (s+r)) x

def Restarts (ε : ℝ) (u v : ST) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → ∀ x,
    u (s+t) x = sweep (kernel ε t) (u s) x + response ε v s t x

variable {ε η a b s t x C d : ℝ} {u v : ST}

theorem OnStrips.atPoint (h : OnStrips u) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (Function.uncurry u) (t,x) :=
  h.cont.continuousAt (prod_mem_nhds (Ioi_mem_nhds ht) univ_mem)

theorem OnStrips.tendsto {α : Type*} {l : Filter α} {A X : α → ℝ} (h : OnStrips u)
    (ht : 0 < t) (hA : Tendsto A l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => u (A i) (X i)) l (𝓝 (u t x)) :=
  (h.atPoint ht x).tendsto.comp (hA.prodMk_nhds hX)

theorem OnStrips.space (h : OnStrips u) (ht : 0 < t) : Continuous (u t) :=
  continuous_iff_continuousAt.mpr fun _ => h.tendsto ht tendsto_const_nhds tendsto_id

theorem OnStrips.time (h : OnStrips u) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun r => u r x) t := h.tendsto ht tendsto_id tendsto_const_nhds

theorem OnStrips.uniform (h : OnStrips u) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u t x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := h.bounded t t ht
  exact ⟨C,hC,hh t (left_mem_Icc.mpr le_rfl)⟩

theorem OnStrips.heatX_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A S X : α → ℝ} (h : OnStrips u) (hε : 0 < ε) (ha : 0 < a) (hs : 0 < s)
    (hA : Tendsto A l (𝓝 a)) (hS : Tendsto S l (𝓝 s)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => sweep (kernelX ε (A i)) (u (S i)) (X i)) l
      (𝓝 (sweep (kernelX ε a) (u s) x)) := by
  obtain ⟨C,_,hh⟩ := h.bounded (s/2) (s+1) (half_pos hs)
  refine heatX_bdd_limit (C := C) hε ha hA ?_ fun z => h.tendsto hs hS (hX.sub_const z)
  filter_upwards [hS.eventually (Icc_mem_nhds (half_lt_self hs) (show s < s+1 by linarith))]
    with i hi
  exact ⟨h.space ((half_pos hs).trans_le hi.1),hh _ hi⟩

theorem OnStrips.twice_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A S X : α → ℝ} (h : OnStrips u) (hε : 0 < ε) (ha : 0 < a) (hs : 0 < s)
    (hA : Tendsto A l (𝓝 a)) (hS : Tendsto S l (𝓝 s)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => twiceHeat ε (A i) (u (S i)) (X i)) l
      (𝓝 (twiceHeat ε a (u s) x)) := by
  obtain ⟨C,_,hh⟩ := h.bounded (s/2) (s+1) (half_pos hs)
  refine twiceHeat_limit (C := C) hε ha hA ?_ fun z => h.tendsto hs hS (hX.sub_const z)
  filter_upwards [hS.eventually (Icc_mem_nhds (half_lt_self hs) (show s < s+1 by linarith))]
    with i hi
  exact ⟨h.space ((half_pos hs).trans_le hi.1),hh _ hi⟩

theorem response_int (hε : 0 < ε) (hv : OnStrips v) (hs : 0 < s) (ht : 0 ≤ t) (x : ℝ) :
    IntegrableOn (fun r => sweep (kernelX ε (t-r)) (v (s+r)) x) (Ioo 0 t) := by
  obtain ⟨M,_,hh⟩ := hv.bounded s (s+t) hs
  have he : ContinuousOn (fun r => sweep (kernelX ε (t-r)) (v (s+r)) x) (Ioo 0 t) :=
    fun r hr => hv.heatX_limit hε (sub_pos.mpr hr.2) (add_pos hs hr.1)
      (continuousWithinAt_id.tendsto.const_sub t) (continuousWithinAt_id.tendsto.const_add s)
      tendsto_const_nhds
  refine ((singular_scaled ht (heatCost ε)).1.mul_const M).mono'
    (he.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  exact heatX_bdd hε (sub_pos.mpr hr.2) (hv.space (add_pos hs hr.1))
    (hh _ ⟨le_add_of_nonneg_right hr.1.le, add_le_add_right hr.2.le _⟩) x

theorem response_increment (hε : 0 < ε) (hv : OnStrips v) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (hb : ∀ r ∈ Ioo 0 t, ∀ z, |v (s+r) (y-z) - v (s+r) (x-z)| ≤ C) :
    |response ε v s t y - response ε v s t x| ≤ heatCost ε * (2 * √t) * C := by
  have hi := response_int hε hv hs ht.le
  obtain ⟨hk,he⟩ := singular_scaled ht.le (heatCost ε)
  rw [sub_zero] at he
  rw [response, response, ← integral_sub (hi y) (hi x), ← he, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((hi y).integrable.sub (hi x)).abs (hk.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  obtain ⟨D,_,hd⟩ := hv.uniform (add_pos hs hr.1)
  rw [← heatX_norm hε (sub_pos.mpr hr.2)]
  exact sweep_increment (heatX_int hε (sub_pos.mpr hr.2)) (hv.space (add_pos hs hr.1))
    hd (hb r hr)


/-- The flux in conservative variables. -/
def flux (A : ℝ → ℝ) (u : ST) : ST := fun t x => A t * (u t x * (1-u t x))

def amplitude (hε : 0 < ε) (hη : 0 < η) (q : D d) (t : ℝ) := F (field (evolveD hε hη q t))

theorem amplitude_cont (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ContinuousOn (amplitude hε hη q) (Ici 0) :=
  continuousOn_const.mul ((continuous_field d).comp_continuousOn (evolveD_mild hε hη q).2.1)

theorem evolveN_strips (hε : 0 < ε) (hη : 0 < η) (q : D d) : OnStrips (evolveN hε hη q) := by
  refine ⟨evolveN_cont hε hη q, fun a b ha => ⟨1,zero_le_one,fun t ht x => ?_⟩⟩
  have hx := evolveN_range hε hη q (ha.trans_le ht.1) x
  rw [abs_of_nonneg hx.1]
  exact hx.2

theorem coefficient_cont {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) :
    ContinuousOn (fun p : ℝ × ℝ => A p.1) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
  hA.comp continuous_fst.continuousOn (fun _ hp => hp.1)

theorem coefficient_bdd {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0))
    (ha : 0 < a) (b : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, |A t| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono (show Icc a b ⊆ Ioi 0 from fun _ ht => ha.trans_le ht.1))
  exact ⟨max K 0, le_max_right _ _,fun t ht => by
    rw [← Real.norm_eq_abs]; exact (hK t ht).trans (le_max_left _ _)⟩

theorem flux_strips {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u) :
    OnStrips (flux A u) := by
  refine ⟨(coefficient_cont hA).mul (hu.cont.mul (continuousOn_const.sub hu.cont)), ?_⟩
  intro a b ha
  obtain ⟨K,hK,hk⟩ := coefficient_bdd hA ha b
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  refine ⟨K*(M*(1+M)), by positivity, fun t ht x => ?_⟩
  simp only [flux, abs_mul]
  exact mul_le_mul (hk t ht)
    (mul_le_mul (hm t ht x)
      ((abs_sub _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (hm t ht x)))
      (abs_nonneg _) hM) (by positivity) hK

theorem flux_increments {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hu : OnStrips u) :
    FluxIncrements u (flux A u) := by
  intro a b ha
  obtain ⟨K,hK,hk⟩ := coefficient_bdd hA ha b
  obtain ⟨M,hM,hm⟩ := hu.bounded a b ha
  refine ⟨K*(1+M+M), by positivity, fun t ht x y => ?_⟩
  rw [flux, flux, ← mul_sub, show u t y * (1-u t y) - u t x * (1-u t x) =
    (1-u t x-u t y)*(u t y-u t x) by ring, abs_mul, abs_mul, ← mul_assoc]
  have h : |1-u t x-u t y| ≤ 1+M+M := (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (hm t ht x))) (hm t ht y))
  exact mul_le_mul (mul_le_mul (hk t ht) h (abs_nonneg _) hK)
    (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (by positivity)

theorem evolveN_restarts (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    Restarts ε (evolveN hε hη q) (flux (amplitude hε hη q) (evolveN hε hη q)) := by
  intro s t hs ht x
  have h := ambientFlow_segment hε hη q.val (add_pos hs ht).le
  refine (h.profile_restart hε hη hs ht le_rfl x).trans (congrArg (sweep (kernel ε t) (evolveN hε hη q s) x + ·) ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' : s+r ∈ Ioc 0 (s+t) := ⟨add_pos hs hr.1, add_le_add_right hr.2.le _⟩
  have he := h.profile_flux hε hr'
  have hf : (advect (ambientFlow hε hη q.val (s+r)) : ℝ → ℝ) =ᵐ[volume]
      flux (amplitude hε hη q) (evolveN hε hη q) (s+r) := by
    filter_upwards [he] with y hy
    rw [hy, mobility_eq (h.physical hε hη hr' y)]
    rfl
  exact congrFun (sweep_congr (EventuallyEq.refl _ _) hf) x

end PeriodicFronts
