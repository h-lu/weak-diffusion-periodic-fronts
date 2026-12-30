module
public import Solutions.ReturnFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Whole-time classical periodic extension of a returning datum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {p q : D d} {f g : ℝ → ℝ}

variable {U : Evolution d} {r b T a j L : ℝ} {Y : ℝ → X d} {E s G w : ℝ → ℝ}

theorem Plan.Flow.periodic_extension (h : Flow ε η U) (hT : 0 < T)
    (hp : base (U p T) = p) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Y, ClassicalOn ε η univ Y ∧ Function.Periodic Y T ∧ base (Y 0) = p ∧
      ∀ t, 0 ≤ t → Y t = U p t := by
  have he (t : ℝ) (ht : 0 ≤ t) : U p (t+T) = U p t := by
    rw [add_comm,← h.2.2.2.1 p T t hT ht,hp]
  have hn (n : ℕ) : U p ((n:ℝ)*T) = U p 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,he _ (by positivity),ih]
  have hx : U p 0 ∈ omega U p := omega_of_sequence
    (tendsto_natCast_atTop_atTop.atTop_mul_const hT) (tendsto_const_nhds.congr fun n => (hn n).symm)
  obtain ⟨Y,hY,hy,hy₀⟩ := h.omega_path (h.precompact hε hη p one_pos) hx
  have hbase : base (Y 0) = p := by
    rw [hy₀,← show U p T = U p 0 by simpa using he 0 le_rfl,hp]
  have hc := hY.classical h
  refine ⟨Y,hc,?_,hbase,fun t ht => ?_⟩
  · intro s
    rw [hY _ _ hT]
    have hh : IsClosed {x : X d | U (base x) T = x} :=
      isClosed_eq ((h.2.2.1 T hT).comp (continuous_base _)) continuous_id'
    suffices hsub : closure (U p '' Ici 1) ⊆ {x : X d | U (base x) T = x} from
      hsub (hy s 1 one_pos)
    apply closure_minimal _ hh
    rintro _ ⟨t,ht,rfl⟩
    exact (h.2.2.2.1 p t T (one_pos.trans_le ht) hT.le).trans (he t (zero_le_one.trans ht))
  simpa only [hbase,zero_add] using (h.2.2.2.2 _ hc 0 t ht).symm

theorem GateRun.transfer (h : GateRun E s j L a b r) (ha : 0 ≤ a)
    (he : ∀ t, 0 ≤ t → E t = G t) (hs : s b = w b) :
    GateRun G w j L a b r := by
  have hd (t : ℝ) (ht : a < t) : deriv G t = deriv E t :=
    EventuallyEq.deriv_eq (Eventually.mono (Ioi_mem_nhds (ha.trans_lt ht)) fun _ hu =>
      (he _ (le_of_lt hu)).symm)
  obtain ⟨v,hv,hz,hv',hl,hr⟩ := h.zero
  refine ⟨h.later,(he b (ha.trans h.later.le)).symm.trans h.endpoint,
    h.transverse.trans_eq (hd b h.later).symm,?_,by rw [← hs];exact h.close,
    v,hv,(he v (ha.trans hv.1.le)).symm.trans hz,hv'.trans_eq (hd v hv.1).symm,?_,?_⟩
  · intro t ht
    rw [← he _ (ha.trans ht.1)]
    exact h.first _ ht
  · intro t ht
    rw [← he _ (ha.trans ht.1)]
    exact hl _ ht
  intro t ht
  rw [← he _ (ha.trans (hv.1.le.trans ht.1.le))]
  exact hr _ ht

structure ClosedTurn (ε η : ℝ) (Y : ℝ → X d) (T : ℝ) : Prop where
  classical : ClassicalOn ε η univ Y
  periodic : Function.Periodic Y T
  sections : ∃ r b, ToRight Y 0 b r ∧ ToLeft Y b T r

theorem closed_turn_small (d : ℝ) (hs : floorS d < sLow) :
    Small fun ε η => ∃ Y : ℝ → X d, ∃ T, ClosedTurn ε η Y T := by
  apply (returning_small d hs).imp
  intro ε η hε hη hu
  obtain ⟨p,r,b,T,ht,he⟩ := hu hε hη
  have hf := physical_flow d hε hη
  obtain ⟨Y,hc,hper,h₀,hy⟩ := hf.periodic_extension ht.pos
    ((evolveX_base hε hη p ht.pos).trans he) hε hη
  have hv (t : ℝ) (ht : 0 ≤ t) : evolveD hε hη p t = base (Y t) := by
    rcases ht.eq_or_lt with rfl|ht
    · rw [evolveD_zero,h₀]
    rw [hy _ ht.le,evolveX_base hε hη p ht]
  have hE (t : ℝ) (ht : 0 ≤ t) : (field ∘ evolveD hε hη p) t = electric Y t :=
    congrArg field (hv _ ht)
  have hS (t : ℝ) (ht : 0 ≤ t) : (observe ∘ evolveD hε hη p) t = sensor Y t :=
    congrArg observe (hv _ ht)
  exact ⟨Y,T,hc,hper,r,b,ht.right.transfer le_rfl hE (hS b ht.right.later.le),
    ht.left.transfer ht.right.later.le (fun t h => congrArg Neg.neg (hE t h))
      (congrArg Neg.neg (hS T ht.pos.le))⟩

end PeriodicFronts

