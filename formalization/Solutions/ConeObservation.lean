module
public import Solutions.ConeBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Feedback response at a maximum of the weighted field difference
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace FieldCone
variable {a b K : ℝ} {Q P : ℝ → D d} {u v : ST}

/-- Scalar distance on the density component alone. -/
def gap (p q : D d) := dist p.val.fst q.val.fst

theorem gap_eq (p q : D d) :
    gap p q = ∫ z, |density p z - density q z| := by
  have he := dist_data p q
  rw [Subtype.dist_eq,WithLp.prod_dist_eq_of_L1,Real.dist_eq] at he
  exact add_right_cancel he

theorem bound_anchor {p q : D d} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : f =ᵐ[volume] density p) (hq : g =ᵐ[volume] density q) (x : ℝ) :
    |anchored f x - anchored g x| ≤ gap p q := by
  have hm := hp.sub hq
  have hi : Integrable (fun z => f z - g z) := (difference_integrable p q).congr hm.symm
  rw [anchored,anchored,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),gap_eq,← integral_congr_ae
      (show (fun z => |f z-g z|) =ᵐ[volume] fun z => |density p z-density q z| from
        hm.mono fun _ hz => congrArg abs hz)]
  have hh := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := fun z => f z - g z) (a := 0) (b := x) (μ := volume)
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans (setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _))

theorem primitive_at_end (hu : HasProfile ε Q u) (hv : HasProfile ε P v)
    (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc a b, |field (Q t) - field (P t)| ≤ K * exp (112*(t-b))) :
    ∀ x : ℝ, |primitive ε a Q u b x - primitive ε a P v b x| ≤ gap (Q a) (P a) + K/16 := by
  obtain ⟨M,hM,hm⟩ := coefficient_bdd hu.coeff_cont ha b
  obtain ⟨C,hC⟩ := hu.primitive_diff_bound hv ha b
  refine exp_both (u := fun t x => primitive ε a Q u t x - primitive ε a P v t x)
    hε hM dist_nonneg hK ((hu.primitive_cont ha).sub (hv.primitive_cont ha)) hC ?_ ?_ hab
  · intro x
    simp only [primitive,anchorFlux,intervalIntegral.integral_same,add_zero]
    exact bound_anchor (hu.profile.space ha) (hv.profile.space ha)
      (hu.version _ ha) (hv.version _ ha) _
  intro t ht x
  let V := coeff Q t * (1-u t x-v t x)
  have ht' := ha.trans ht.1
  have h₁ := hu.range t ht' x
  have h₂ := hv.range t ht' x
  refine ⟨_,_,_,V,(hu.primitive_contact ha ht.1 x).sub (hv.primitive_contact ha ht.1 x),?_,?_⟩
  · unfold V
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hm t (Ioc_subset_Icc_self ht))
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  suffices he : |7 * (field (Q t) - field (P t)) * (v t x * (1-v t x))| ≤
      7*K*exp (112*(t-b)) by
    convert he using 2
    unfold V boundaryFlux flux coeff F
    ring
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7),mul_assoc 7 K]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (h t (Ioc_subset_Icc_self ht)) (by norm_num))
  rw [abs_of_nonneg (mul_nonneg h₂.1 (sub_nonneg.mpr h₂.2))]
  linarith [h₂.2,sq_nonneg (v t x)]

theorem response (hu : HasProfile ε Q u) (hv : HasProfile ε P v)
    (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc a b, |field (Q t) - field (P t)| ≤ K * exp (112*(t-b))) :
    |observe (Q b) - observe (P b)| ≤ 8*gap (Q a) (P a) + K/2 := by
  have hb := ha.trans_le hab
  have hh := primitive_at_end hu hv hε ha hab hK h
  have h₀ := hh 0
  simp only [primitive,anchored,intervalIntegral.integral_same,zero_add] at h₀
  have he (x : ℝ) : |anchored (u b) x - anchored (v b) x| ≤ 2*(gap (Q a) (P a)+K/16) := by
    have hx := hh x
    rw [primitive,primitive,add_sub_add_comm] at hx
    have hl := abs_sub (anchored (u b) x - anchored (v b) x +
      (anchorFlux ε a Q u b - anchorFlux ε a P v b)) (anchorFlux ε a Q u b - anchorFlux ε a P v b)
    rw [add_sub_cancel_right] at hl
    exact hl.trans (by rw [two_mul]; exact add_le_add hx h₀)
  have hl := le_of_tendsto ((hu.anchored_left hb).sub (hv.anchored_left hb)).abs
    (Eventually.of_forall he)
  rw [abs_le] at hl ⊢
  constructor <;> linarith only [hl.1,hl.2]

end FieldCone
end PeriodicFronts
