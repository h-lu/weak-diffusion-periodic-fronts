module
public import Solutions.ForwardProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Flux through fixed and moving cuts of the forward solution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {P : ℝ → D d}

def cutFlux (ε : ℝ) (p : D d) (x : ℝ) :=
  B (frontLevel p x)*F (field p) + 4*ε*deriv (frontN p) (d+x)

namespace Forward

theorem N_scalar (h : Forward ε η P) (ht : 0 < t) :
    frontN (P t) = scalarN ε P t :=
  frontN_version ((h.mild.prescribed.regular h.visc).zero.space ht)
    (h.mild.prescribed.version h.visc ht)

theorem tail_time (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun r => frontTail (P r) x) (cutFlux ε (P t) x) t := by
  let n := scalarN ε P
  have hu := h.mild.prescribed.hasProfile h.visc
  have hv := h.mild.prescribed.regular h.visc
  have he := ((hu.primitive_time (half_pos ht) (half_lt_self ht) (d-x)).const_mul 4).const_add
    (observe (P (t/2)))
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [boundaryFlux,flux,coeff,spatialD,← h.N_scalar ht,cutFlux,B,frontLevel,
      (h.front t).reflect,slope_symmetric (h.front t).diff (h.front t).reflect]
    ring
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with r hr
  have hr' : t/2 < r := hr
  have hf := hu.observation hv (half_pos ht) hr'.le
  rw [frontTail,h.N_scalar ((half_pos ht).trans hr')]
  unfold primitive
  linarith only [hf]

theorem N_cont (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => frontN (P z.1) z.2) (t,x) :=
  (h.smooth ht x).continuousAt

theorem slope_cont (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (frontN (P z.1)) z.2) (t,x) := by
  refine ((h.mild.prescribed.regular h.visc).one.atPoint ht x).congr ?_
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds ht) (univ_mem : (univ : Set ℝ) ∈ 𝓝 x)]
    with z hz
  change deriv (scalarN ε P z.1) z.2 = deriv (frontN (P z.1)) z.2
  rw [h.N_scalar hz.1]

theorem tail_plane (h : Forward ε η P) (ht : 0 < t) (x : ℝ) :
    HasFDerivAt (Function.uncurry (frontTail ∘ P))
      (twoPartials (cutFlux ε (P t) x) (-4*frontN (P t) (d-x))) (t,x) := by
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x), 0 < z.1 :=
    (continuous_fst.tendsto _).eventually (Ioi_mem_nhds ht)
  have hb := (h.N_cont ht (d+x)).comp (x := (t,x))
    (continuousAt_fst.prodMk_nhds (continuousAt_const.add continuousAt_snd))
  have hd := (h.slope_cont ht (d+x)).comp (x := (t,x))
    (continuousAt_fst.prodMk_nhds (continuousAt_const.add continuousAt_snd))
  refine (strict_of_partials (p := (t,x)) (w := fun t x => -4*frontN (P t) (d-x))
    (v := fun t => cutFlux ε (P t)) (u := frontTail ∘ P)
    (hn.mono fun z hz => h.tail_time hz z.2)
    (Eventually.of_forall fun z => (h.front z.1).tail_deriv z.2) ?_ ?_).hasFDerivAt
  · exact ((B_cont.continuousAt.comp ((continuousAt_const.mul hb).sub continuousAt_const)).mul
      (continuousAt_const.mul (h.field_cont.comp continuous_fst).continuousAt)).add
        (continuousAt_const.mul hd)
  have hm := (h.N_cont ht (d-x)).comp (x := (t,x))
    (continuousAt_fst.prodMk_nhds (continuousAt_const.sub continuousAt_snd))
  exact continuousAt_const.mul hm

theorem cost_time (h : Forward ε η P) (ht : 0 < t) (hy : y ∈ openLevels) :
    HasDerivAt (fun s => frontCost (P s) y)
      (B y*F (field (P t)) + 2*ε*(1/frontV (P t) y)) t := by
  let Q (s : ℝ) := frontQ (P s) y
  have hg : HasDerivAt Q (deriv Q t) t := (h.Q_diff ht hy).hasDerivAt
  have hd := (h.tail_plane ht (Q t)).comp_hasDerivAt (f := fun s => (s,Q s)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) hg)
  refine (hd.fun_add (hg.const_mul (2*(1-y)))).congr_deriv ?_
  have he : 2*frontN (P t) (d+Q t)-1 = y := (h.front t).level_Q hy
  rw [twoPartials_apply,cutFlux,(h.front t).level_Q hy,(h.front t).reflect,frontV,
    one_div,one_div,inv_inv,show frontN (P t) (d+Q t) = (y+1)/2 by linarith only [he]]
  ring

theorem radius_time (h : Forward ε η P) (ht : 0 < t) :
    HasDerivAt (frontR ∘ P) (F (field (P t)) + 2*ε*(1/frontV (P t) 0)) t := by
  have he := h.cost_time ht (levels_open zero_level)
  rw [show B 0 = 1 by norm_num [B],one_mul] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun s => (h.front s).cost_zero.symm)

theorem sensor_time (h : Forward ε η P) (ht : 0 < t) :
    HasDerivAt (observe ∘ P) (cutFlux ε (P t) |d|) t := by
  refine ((h.tail_time ht |d|).add_const (floorS d)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  change observe (P s) = frontTail (P s) |d| + floorS d
  rw [(h.front s).tail_observe,sub_add_cancel]

end Forward
end PeriodicFronts

