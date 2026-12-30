module
public import Solutions.CentreContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Propagation of the central pressure bound by first contact
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b l : ℝ}

theorem strip_positive {f : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (-l) l))
    (ha : ∀ y ∈ Icc (-l) l, 0 < f a y)
    (hs : ∀ t ∈ Icc a b, 0 < f t (-l) ∧ 0 < f t l)
    (hd : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo (-l) l, f t y = 0 → (∀ z ∈ Icc (-l) l, 0 ≤ f t z) →
      ∃ v : ℝ, HasDerivAt (fun s => f s y) v t ∧ 0 < v) :
    ∀ y ∈ Icc (-l) l, 0 < f b y := by
  intro y hy
  by_contra! he
  let S := Icc a b ×ˢ Icc (-l) l
  have hk : IsCompact (S ∩ Function.uncurry f ⁻¹' Iic 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic)
      inter_subset_left
  obtain ⟨⟨t,z⟩,⟨⟨ht,hz⟩,hu⟩,hm⟩ := hk.exists_isMinOn
    ⟨(b,y),⟨right_mem_Icc.mpr hab,hy⟩,he⟩ continuous_fst.continuousOn
  change f t z ≤ 0 at hu
  have ht' := ht.1.lt_of_ne (by rintro rfl; exact hu.not_gt (ha _ hz))
  have hz' : z ∈ Ioo (-l) l :=
    ⟨hz.1.lt_of_ne (by rintro rfl; exact hu.not_gt (hs _ ht).1),
      hz.2.lt_of_ne (by rintro rfl; exact hu.not_gt (hs _ ht).2)⟩
  have hi (u : ℝ) (hu : u ∈ Icc (-l) l) (s : ℝ) (hs : s ∈ Ico a t) : 0 < f s u :=
    lt_of_not_ge fun h => hs.2.not_ge (hm (show (s,u) ∈ S ∩ Function.uncurry f ⁻¹' Iic 0
      from ⟨⟨⟨hs.1,hs.2.le.trans ht.2⟩,hu⟩,h⟩))
  have hl (u : ℝ) (hu : u ∈ Icc (-l) l) : 0 ≤ f t u := by
    have hv : ContinuousOn (fun s => f s u) (Icc a b) :=
      hc.comp (continuous_id'.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hu⟩)
    exact ge_of_tendsto ((hv _ ht).mono_of_mem_nhdsWithin
      (s := Iio t) (mem_of_superset (Ico_mem_nhdsLT ht')
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))
      (Eventually.mono (Ico_mem_nhdsLT ht') fun s hs => (hi u hu s hs).le)
  obtain ⟨v,hv,hv'⟩ := hd t ⟨ht',ht.2⟩ z hz' (hu.antisymm (hl _ hz)) hl
  apply (neg_neg_of_pos hv').not_ge
  apply deriv_left_sign ht' hv.neg.hasDerivWithinAt
  intro s hs
  rcases hs.2.eq_or_lt with rfl|hs'
  · exact le_rfl
  exact neg_le_neg (hu.trans (hi z hz s ⟨hs.1,hs'⟩).le)

def centreValue (p : X d) (y : ℝ) :=
  centreD y * stateV p y - centreU (stateR p - sZero) y

theorem centre_start (hr : |stateR p - sZero| ≤ centreTol)
    (hy : y ∈ Icc (-testLevel) testLevel) (hv : 1/500 ≤ stateV p y) :
    0 < centreValue p y := by
  unfold centreValue
  have hd := (centreD_bounds hy).1
  linarith only [(centreU_bounds hr hy).2,mul_le_mul hd hv
    (by norm_num) (show 0 ≤ centreD y by linarith)]

theorem centre_nonnegative (hv : 0 < stateV p y) (hy : y ∈ openLevels) :
    0 ≤ centreValue p y ↔ centreU (stateR p - sZero) y * stateP p y - centreD y ≤ 0 := by
  rw [centreValue,stateP_eq _ hy,← mul_div_assoc,mul_one,sub_nonpos,div_le_iff₀ hv,sub_nonneg]

theorem centre_zero (hv : 0 < stateV p y) (hy : y ∈ openLevels)
    (he : centreValue p y = 0) : centreU (stateR p - sZero) y * stateP p y - centreD y = 0 := by
  rw [centreValue,sub_eq_zero] at he
  rw [stateP_eq _ hy,← he,mul_assoc,mul_one_div_cancel hv.ne',mul_one,sub_self]

theorem centre_improve (hr : |stateR p - sZero| ≤ centreTol) (hv : 0 < stateV p 0)
    (he : 0 ≤ centreValue p 0) : stateP p 0 ≤ 995000 := by
  have h := (centre_nonnegative hv (levels_open zero_level)).mp he
  have h₀ : (0:ℝ) ∈ Icc (-testLevel) testLevel := by norm_num [testLevel]
  have hp : 0 < stateP p 0 := by
    rw [stateP_eq _ (levels_open zero_level)]; exact one_div_pos.mpr hv
  have hb := mul_le_mul_of_nonneg_right (centreU_bounds hr h₀).1 hp.le
  rw [show centreD 0 = 99/100 by norm_num [centreD]] at h
  linarith only [h,hb]


theorem FullProfile.centreValue_deriv (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => centreValue (Y s) y)
      (centreD y * ε * (-2*stateP (Y t) 0 - deriv (deriv (stateP (Y t))) y)) t := by
  have he : stateP (Y t) =ᶠ[𝓝 y] inverseSlope (quantile d n) t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz => h.stateP_eq t hz
  have hv := ((h.slope_time t hy).const_mul (centreD y)).congr_of_eventuallyEq
    (f₁ := fun s => centreD y * stateV (Y s) y) (Eventually.of_forall
      fun s => congrArg (centreD y * ·) (h.stateV_eq s hy))
  have hr := (((h.radius_deriv hc hε hη t).sub_const sZero).mul_const
    (centreD y)).const_add (1/1000000)
  refine (hv.fun_sub hr).congr_deriv ?_
  rw [he.deriv.deriv_eq]
  ring

theorem Invariant.centre_barrier (h : Invariant ε η K) (hY : CompleteIn ε η K Y)
    (hn : FullProfile ε Y n) (hr : ∀ p ∈ K, |stateR p - sZero| ≤ centreTol)
    (hp : ∀ p ∈ K, stateP p testLevel ≤ 4 ∧ 1/4 ≤ stateV p testLevel)
    (t : ℝ) : stateP (Y t) 0 ≤ 995000 := by
  let J := Icc (-testLevel) testLevel
  have hJ : J ⊆ openLevels := wall_interval test_mem.2
  have hm (s : ℝ) := (hY.2 s).1
  have hb (q : X d) (hq : q ∈ K) : stateR q ≤ 4 := by
    have hh := (abs_le.mp (hr q hq)).2
    norm_num [sZero,R,centreTol] at hh
    linarith
  obtain ⟨a,ha,hv⟩ := h.early_centre hY hn hb (fun p hp' => (hp p hp').1) t
  have hc : ContinuousOn (fun z : ℝ × ℝ => centreValue (Y z.1) z.2) (Icc a t ×ˢ J) := by
    have hy := continuousOn_univ.mp hY.1.1
    have hd : Continuous (fun z : ℝ × ℝ => centreD z.2) :=
      continuous_const.sub (continuous_snd.pow 2)
    have h₁ : ContinuousOn (fun z : ℝ × ℝ => stateV (Y z.1) z.2) (Icc a t ×ˢ J) :=
      h.stateV_cont.comp (f := fun z : ℝ × ℝ => (Y z.1,z.2)) ((hy.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun z hz => ⟨hm z.1,hJ hz.2⟩)
    have h₂ : ContinuousOn (fun z : ℝ × ℝ => stateR (Y z.1)) (Icc a t ×ˢ J) :=
      h.stateR_cont.comp (f := fun z : ℝ × ℝ => Y z.1) (hy.comp continuous_fst).continuousOn (fun z _ => hm z.1)
    exact (hd.continuousOn.mul h₁).sub (continuousOn_const.add
      ((h₂.sub continuousOn_const).mul hd.continuousOn))
  have h₀ : (0:ℝ) ∈ J := by norm_num [J,testLevel]
  refine centre_improve (hr _ (hm t)) (h.stateV_pos (hm t) (hJ h₀)) (le_of_lt
    (strip_positive (f := fun s => centreValue (Y s)) ha hc ?_ ?_ ?_ 0 h₀))
  · intro y hy
    exact centre_start (hr _ (hm a)) hy (hv.trans (hn.stateV_min _ (hJ hy)))
  · intro s _
    have hy : testLevel ∈ J := by norm_num [J,testLevel]
    have hz : -testLevel ∈ J := by norm_num [J,testLevel]
    have hh : 1/500 ≤ stateV (Y s) testLevel := by linarith only [(hp _ (hm s)).2]
    exact ⟨centre_start (hr _ (hm s)) hz (by rw [hn.stateV_reflect _ test_open]; exact hh),
      centre_start (hr _ (hm s)) hy hh⟩
  intro s _ y hy he hl
  have hy' : y ∈ J := Ioo_subset_Icc_self hy
  have hx := hJ hy'
  have hw := hr _ (hm s)
  have hz := centre_improve hw (h.stateV_pos (hm s) (hJ h₀)) (hl _ h₀)
  have hp' : |stateP (Y s) y| ≤ 995000 := by
    rw [abs_of_pos (h.stateP_pos (hm s) hx),stateP_eq _ hx]
    rw [stateP_eq _ (hJ h₀)] at hz
    exact (one_div_le_one_div_of_le (h.stateV_pos (hm s) (hJ h₀))
      (hn.stateV_min s hx)).trans hz
  have hg := centre_contact (hn.stateP_smooth s hx) hy' hw hp' hz (by
    apply Eventually.mono (Icc_mem_nhds hy.1 hy.2)
    intro z hz'
    dsimp only
    rw [centre_zero (h.stateV_pos (hm s) hx) hx he]
    exact (centre_nonnegative (h.stateV_pos (hm s) (hJ hz')) (hJ hz')).mp (hl z hz'))
  exact ⟨_,hn.centreValue_deriv hY.1 h.visc h.relax s hx,mul_pos (mul_pos
    (by linarith only [(centreD_bounds hy').1]) h.visc) (sub_pos.mpr hg)⟩

theorem Invariant.centre_bound {K : Set (X 0)} (h : Invariant ε η K)
    (hr : ∀ p ∈ K, |stateSensor p - sZero| ≤ centreTol)
    {q : X 0} (hq : q ∈ K) : stateP q 0 ≤ 995000 := by
  obtain ⟨Y,n,hY,hn,rfl⟩ := h.traj hq
  apply h.centre_barrier hY hn (fun p hp => by rw [stateR_zero]; exact hr p hp)
  intro p hp
  apply h.test_pressure _ hp
  intro q hq
  rw [stateR_zero]
  have hg := abs_le.mp (hr q hq)
  norm_num [sZero,R,centreTol] at hg
  constructor <;> linarith only [hg.1,hg.2]

end PeriodicFronts

