module
public import Solutions.ForwardReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strict positivity after smoothing a limit of initial fronts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {P : ι → D d} {S : ι → ℝ}

theorem evolveN_point_limit (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t)
    (hP : Tendsto P l (𝓝 p)) (hS : Tendsto S l (𝓝 t)) (x : ℝ) :
    Tendsto (fun i => evolveN hε hη (P i) (S i) x) l (𝓝 (evolveN hε hη p t x)) ∧
    Tendsto (fun i => deriv (evolveN hε hη (P i) (S i)) x) l
      (𝓝 (deriv (evolveN hε hη p t) x)) := by
  have hd := (tendsto_iff_dist_tendsto_zero.mp (((continuous_jet d).tendsto _).comp
    (evolveX_tendsto hε hη ht hP hS))).const_mul 2
  rw [mul_zero] at hd
  have hv (q : D d) (s : ℝ) (hs : 0 < s) :
      evolveN hε hη q s =ᵐ[volume] density (base (evolveX hε hη q s)) := by
    rw [evolveX_base _ _ _ hs]
    exact evolveN_ae hε hη q hs
  have he := (hS.eventually_const_lt ht).mono fun i hi =>
    point_gap ((evolveN_regular hε hη _).contDiff hi) ((evolveN_regular hε hη _).contDiff ht)
      (hv (P i) _ hi) (hv p _ ht) x
  constructor
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (he.mono fun _ hi => by rw [Real.dist_eq]; exact hi.1) hd)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (he.mono fun _ hi => by rw [Real.dist_eq]; exact hi.2) hd)

theorem scalar_evolve (hε : 0 < ε) (hη : 0 < η) (p : D d) :
    scalarN ε (evolveD hε hη p) = evolveN hε hη p := by
  rw [scalarN,evolveD_zero]
  rfl

theorem closure_shape (hε : 0 < ε) (hη : 0 < η)
    (hp : p ∈ closure {q : D d | Front q}) (ht : 0 < t) :
    Front (evolveD hε hη p t) := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hp
  have hm (i : ℕ) (s : ℝ) (hs : 0 < s) : FrontShapeAt d (evolveN hε hη (u i) s) := by
    rw [← scalar_evolve]
    exact Front.future_shape (hu i) (evolveD_mild hε hη _).prescribed hε (evolveD_zero _ _ _) hs
  let n := evolveN hε hη p
  have hd (s : ℝ) (hs : 0 < s) := evolveN_point_limit hε hη hs hl tendsto_const_nhds
  have hn (s : ℝ) (hs : 0 < s) (x : ℝ) : 0 ≤ deriv (n s) x :=
    ge_of_tendsto (hd s hs x).2 (Eventually.of_forall fun i => (hm i s hs).pos x |>.le)
  have hY := (evolveD_mild hε hη p).prescribed
  have hr : SpatialRegular n := evolveN_regular hε hη _
  have h₀ := half_pos ht
  obtain ⟨ha,hb⟩ := evolveN_ends hε hη p h₀
  obtain ⟨w,hw⟩ := positive_slope_somewhere ((hr.contDiff h₀).differentiable (by norm_num)) ha hb
  obtain ⟨M,C,_,_,hv⟩ := hY.slope_linear hε ht
  rw [scalar_evolve] at hv
  have hpos (x : ℝ) : 0 < deriv (n t) x :=
    linear_strict hε h₀ (half_lt_self ht) hr.one
      (fun _ hu => hv _ ⟨h₀.trans hu.1,hu.2⟩) (fun _ hu => hn _ (h₀.trans_le hu.1)) hw x
  have hi : StrictMono (n t) := strictMono_of_deriv_pos hpos
  have hD := hr.contDiff ht
  suffices h : FrontShapeAt d (n t) from h.front (evolveN_ae _ _ _ ht)
  refine ⟨hD.differentiable (by norm_num),hD.continuous_deriv (by norm_num),hpos,?_,?_,?_⟩
  · intro x
    have hb := hY.bounds hε ht
    rw [scalar_evolve] at hb
    exact ⟨(hb _).1.trans_lt (hi (sub_one_lt x)),
      (hi (lt_add_one x)).trans_le (hb _).2⟩
  · intro x
    exact tendsto_nhds_unique (hd t ht _).1 (((hd t ht _).1.const_sub 1).congr
      fun i => ((hm i t ht).reflect x).symm)
  intro x y hxy
  exact le_of_tendsto_of_tendsto (hd t ht _).2 (hd t ht _).2
    (Eventually.of_forall fun i => (hm i t ht).order x y hxy)

theorem section_closed_at_front {M C ρ : ℝ} (hM : 0 < M) (hp : Front p)
    (he : p ∈ closure (leftSection d M C ρ)) : SectionData M C ρ p := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp he
  change ∀ n, SectionData M C ρ (u n) at hu
  have hf := Eventually.of_forall (f := atTop) fun n => (hu n).front
  refine ⟨hp,tendsto_nhds_unique (((continuous_field d).tendsto _).comp hl)
    (tendsto_const_nhds.congr fun i => (hu i).electric.symm),
    isClosed_Icc.mem_of_tendsto (((continuous_observe d).tendsto _).comp hl)
      (Eventually.of_forall fun i => (hu i).sensor),?_,?_⟩
  · rw [hp.cap_iff hM]
    refine (le_abs_self _).trans (derivative_bound hM.le ?_ (hp.diff d).hasDerivAt)
    intro x y
    exact le_of_tendsto ((hp.N_tendsto hf hl y).sub (hp.N_tendsto hf hl x)).abs
      (Eventually.of_forall fun i => (hu i).lip hM y x)
  intro y hy
  exact le_of_tendsto ((hp.cost_tendsto hf hl (levels_open hy)).sub
    ((hp.R_tendsto hf hl).mul_const (B y))) (Eventually.of_forall fun i => (hu i).wall y hy)

end PeriodicFronts

