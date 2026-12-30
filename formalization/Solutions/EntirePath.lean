module
public import Solutions.LimitSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entire trajectories through every point in a limit set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η s t : ℝ} {q : D d} {U : Evolution d} {x : X d} {Y : ℝ → X d}

/-- The positive-time transition law, with a domain extending unboundedly into the past. -/
def EntirePath (U : Evolution d) (Y : ℝ → X d) : Prop :=
  ∀ s t : ℝ, 0 < t → Y (s+t) = U (base (Y s)) t

theorem EntirePath.at_time (h : EntirePath U Y) (hs : s < t) :
    Y t = U (base (Y s)) (t-s) := by
  simpa only [add_sub_cancel] using h s _ (sub_pos.mpr hs)

theorem Plan.Flow.omega_path (h : Flow ε η U) (hc : IsCompact (closure (U q '' Ici 1)))
    (hx : x ∈ Plan.omega U q) :
    ∃ Y : ℝ → X d, EntirePath U Y ∧ (∀ t, Y t ∈ Plan.omega U q) ∧ Y 0 = x := by
  let K := Plan.omega U q
  have prev (y : K) : ∃ z : K, U (base z.val) 1 = y.val := by
    obtain ⟨z,hz,he⟩ := h.omega_back hc y.property one_pos
    exact ⟨⟨z,hz⟩,he⟩
  choose f hf using prev
  let v (n : ℕ) : K := f^[n] ⟨x,hx⟩
  have hv (n : ℕ) : U (base (v (n+1)).val) 1 = (v n).val := by
    rw [show v (n+1) = f (v n) from Function.iterate_succ_apply' _ _ _]
    exact hf _
  let w (n : ℕ) (t : ℝ) := U (base (v n).val) ((n:ℝ)+t)
  have hw (n : ℕ) (t : ℝ) (ht : 0 < (n:ℝ)+t) : w (n+1) t = w n t := by
    have he := h.2.2.2.1 (base (v (n+1)).val) _ _ one_pos ht.le
    rw [hv] at he
    unfold w
    rw [he,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+t = 1+(n+t) by ring]
  have hstable (t : ℝ) {n m : ℕ} (hn : 0 < (n:ℝ)+t) (hm : n ≤ m) : w m t = w n t := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      exact (hw m t (hn.trans_le (add_le_add_left (Nat.cast_le.mpr hnm) _))).trans ih
  have hp (t : ℝ) : ∃ n : ℕ, 0 < (n:ℝ)+t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t)
    exact ⟨n,by linarith⟩
  choose m hm using hp
  let Y : ℝ → X d := fun t => w (m t) t
  have he (t : ℝ) (n : ℕ) (hn : 0 < (n:ℝ)+t) : Y t = w n t := by
    rcases le_total n (m t) with hmn|hmn
    · exact hstable t hn hmn
    exact (hstable t (hm t) hmn).symm
  refine ⟨Y,?_,fun t => h.omega_forward (v (m t)).property (hm t).le,?_⟩
  · intro s t ht
    rw [he (s+t) (m s) (by linarith [hm s]),he s (m s) (hm s)]
    unfold w
    rw [h.2.2.2.1 _ _ _ (hm s) ht.le,add_assoc]
  · rw [he 0 1 (by norm_num)]
    unfold w
    rw [Nat.cast_one,add_zero]
    exact hv 0


theorem EntirePath.continuous (h : EntirePath U Y) (hf : Flow ε η U) : Continuous Y := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨s,hs⟩ := exists_lt t
  have he := (hf.1 (base (Y s))).1.2.1.1.continuousAt (Ioi_mem_nhds (sub_pos.mpr hs))
  refine (he.comp_of_eq (continuousAt_id.sub (continuousAt_const (y := s))) rfl).congr ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact (h.at_time hr).symm

theorem EntirePath.electric_deriv (h : EntirePath U Y) (hf : Flow ε η U) (t : ℝ) :
    HasDerivAt (electric Y) (feedback (base (Y t))/η) t := by
  obtain ⟨s,hs⟩ := exists_lt t
  have he := (hf.1 (base (Y s))).1.2.1.2.2.1 _ (sub_pos.mpr hs)
  rw [h.at_time hs]
  refine (he.comp_sub_const t s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact congrArg (fun q => field (base q)) (h.at_time hr)

theorem strip_of_charts {u : D d → ST} {n : ST}
    (he : ∀ s t : ℝ, s < t → n t = u (base (Y s)) (t-s))
    (A : (ℝ → ℝ) → ℝ → ℝ)
    (hc : ∀ q, ContinuousOn (Function.uncurry fun t => A (u q t)) (Ioi 0 ×ˢ univ)) :
    Continuous (Function.uncurry fun t => A (n t)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨s,hs⟩ := exists_lt p.1
  have hj := (hc (base (Y s))).continuousAt
    (prod_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hs)) (univ_mem (α := ℝ) (f := 𝓝 p.2)))
  let g (p : ℝ × ℝ) := (p.1-s,p.2)
  have hg : Continuous g := (continuous_fst.sub continuous_const).prodMk continuous_snd
  refine (hj.comp_of_eq hg.continuousAt rfl).congr ?_
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds hs) univ_mem] with a ha
  exact congrArg (fun v => A v a.2) (he s a.1 ha.1).symm


theorem EntirePath.classical (h : EntirePath U Y) (hf : Flow ε η U) :
    ClassicalOn ε η univ Y := by
  have hy := h.continuous hf
  refine ⟨hy.continuousOn,?_,fun t _ => h.electric_deriv hf t,?_⟩
  · exact (((continuous_feedback _).comp ((continuous_base d).comp hy)).div_const η).continuousOn.congr
      fun t _ => (h.electric_deriv hf t).deriv
  choose u hu using fun q => (hf.1 q).1.2.1.2.2.2
  let n (t : ℝ) := u (base (Y (t-1))) 1
  have hi (s t : ℝ) (hs : s < t) := (hu (base (Y s))).2.2.2.2 (t-s) (sub_pos.mpr hs)
  have hv (s t : ℝ) (hs : s < t) : u (base (Y s)) (t-s) =ᵐ[volume] density (base (Y t)) := by
    rw [h.at_time hs]
    exact (hi s t hs).1
  have he (s t : ℝ) (hs : s < t) : n t = u (base (Y s)) (t-s) := by
    have hh : t-1 < t := by linarith
    have hh' := hv (t-1) t hh
    rw [sub_sub_cancel] at hh'
    exact Measure.eq_of_ae_eq (hh'.trans (hv s t hs).symm)
      ((hu _).2.2.2.2 _ one_pos).2.1.continuous (hi s t hs).2.1.continuous
  have hn := strip_of_charts he id (fun q => (hu q).1)
  have hx := strip_of_charts he deriv (fun q => (hu q).2.1)
  have hxx := strip_of_charts he (fun v => deriv (deriv v)) (fun q => (hu q).2.2.1)
  refine ⟨n,hn.continuousOn,hx.continuousOn,hxx.continuousOn,?_,?_⟩
  · have hE : Continuous (electric Y) := (continuous_field _).comp ((continuous_base _).comp hy)
    exact ((continuous_const.mul (hE.comp continuous_fst)).mul
      ((continuous_const.sub (continuous_const.mul hn)).mul hx) |>.add
        (continuous_const.mul hxx)).continuousOn
  intro t _
  obtain ⟨s,hs⟩ := exists_lt t
  have hh := hi s t hs
  dsimp only
  rw [he s t hs]
  refine ⟨hv s t hs,hh.2.1,hh.2.2.1,hh.2.2.2.1,fun x => ⟨(hh.2.2.2.2 x).1,?_⟩⟩
  unfold electric
  rw [h.at_time hs]
  refine (((hh.2.2.2.2 x).2).comp_sub_const t s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact congrFun (he _ _ hr) x

end PeriodicFronts
