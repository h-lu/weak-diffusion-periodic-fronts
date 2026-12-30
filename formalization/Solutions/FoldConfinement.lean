module
public import Solutions.FastPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform tracking between the two folds

The scalar error must be small on a trajectory confined to the increasing
branch. Separation in either direction would persist during a fast crossing.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η τ a b x y r ρ : ℝ} {K : Set (X d)}
  {U : Evolution d} {q : D d} {G E s : ℝ → ℝ}

def BetweenFolds (K : Set (X d)) := ∀ p ∈ K, stateField p ∈ Icc eL eR

theorem reverse_middle : StrictMonoOn reverseR (Icc (-eR) (-eL)) := by
  intro x hx y hy hxy
  exact neg_lt_neg (R_middle ⟨by linarith [hy.2],by linarith [hy.1]⟩
    ⟨by linarith [hx.2],by linarith [hx.1]⟩ (neg_lt_neg hxy))

theorem LegLaws.tracking (h : LegLaws ε η τ G E s) (hf : FastBox ε η r)
    (ha : τ ≤ a) (he : ∀ t, a ≤ t → E t ∈ Icc x y)
    (hm : MonotoneOn G (Icc x y)) (hw : y-x ≤ 4) : G (E a) < s a + 2*r := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := h.fast_overshoot hf ha
    (show y-E a ≤ 4 by linarith [(he _ le_rfl).1]) (fun z hz =>
      hh.trans (hm (he _ le_rfl) ⟨(he _ le_rfl).1.trans hz.1,hz.2⟩ hz.1))
  exact hb'.not_ge (he _ hb.1).2

theorem Invariant.tracking (h : Invariant ε η K) (hs : Slab K ρ) (hf : FastBox ε η r)
    (hb : BetweenFolds K) {p : X d} (hp : p ∈ K) :
    |R (stateField p)-stateSensor p| < 2*r := by
  obtain ⟨Y,hy,rfl⟩ := h.through _ hp
  have he (t : ℝ) : electric Y t ∈ Icc eL eR := hb _ (hy.2 t).1
  have hr (t : ℝ) : (-electric Y) t ∈ Icc (-eR) (-eL) :=
    ⟨neg_le_neg (he t).2,neg_le_neg (he t).1⟩
  have hw : eR-eL ≤ 4 := by linarith [el_bound.1,er_bound.2]
  have hl := (hy.leg_left h.visc h.relax hs 0).tracking hf le_rfl
    (fun t _ => he t) R_middle.monotoneOn hw
  have hu := (hy.leg_right h.visc h.relax hs 0).tracking hf le_rfl
    (fun t _ => hr t) reverse_middle.monotoneOn (by linarith)
  simp only [reverseR,Pi.neg_apply,neg_neg] at hu
  change |R (electric Y 0)-sensor Y 0| < 2*r
  rw [abs_lt]
  constructor <;> linarith

theorem Plan.Dynamics.tracking_late (h : Dynamics ε η U)
    (ht : ∀ p ∈ omega U q, |R (stateField p)-stateSensor p| < 2*r) :
    ∀ᶠ t in atTop, |R (electric (U q) t) - sensor (U q) t| < 2*r := by
  let A : Set (X d) := {p | |R (stateField p)-stateSensor p| < 2*r}
  have ha : IsOpen A :=
    isOpen_lt (((continuous_R.comp (stateField_cont d)).sub (stateSensor_cont d)).abs)
      continuous_const
  exact omega_eventually (h.2 q).1 ha (fun _ hp => ht _ hp)

theorem Plan.Flow.compress (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (ha : 0 < a) (hab : a < b) {k : ℝ} (hk : 0 < k)
    (hf : ∀ t ∈ Icc a b, electric (U q) t ≤ -k) :
    sensor (U q) b - sensor (U q) a ≤ ε/k := by
  have hu := evolveN_hasProfile hε hη q
  have he := hu.observe_negative (evolveN_regular hε hη _) hε ha.le hab
    (show 0 < 7*k by positivity) (fun t ht => by
      have he : field (evolveD hε hη q t) = electric (U q) t :=
        congrArg field (h.base_positive hε hη q (ha.trans_le ht.1)).symm
      rw [coeff,F,he]
      linarith [hf t ht])
  rw [sensor,sensor,h.base_positive hε hη q ha,h.base_positive hε hη q (ha.trans hab)]
  refine he.trans ?_
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end PeriodicFronts
