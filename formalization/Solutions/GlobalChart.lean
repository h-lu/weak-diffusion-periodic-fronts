module
public import Solutions.LocalChart
public import Solutions.ActualTransverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Analytic continuation by short intervals along each actual trajectory
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open STLC3
variable {d ε η a b t T : ℝ} {q : D d} {z : LiftSpace}
variable {hε : 0 < ε} {hη : 0 < η}

/-- The intermediate data and time are parameters of the second chart. -/
theorem Patch.append (hz : Fits q z) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Patch hε hη d z a)
    (h₂ : Patch hε hη d (lifted hε hη q a) b) :
    Patch hε hη d z (a+b) := by
  obtain ⟨F,hF,hf⟩ := h₁
  obtain ⟨G,hG,hg⟩ := h₂
  let x : LiftSpace × ℝ := (z,a+b)
  let I : LiftSpace × ℝ → LiftSpace × ℝ := fun p => (p.1,a)
  let J : LiftSpace × ℝ → LiftSpace × ℝ := fun p => (F (I p),p.2-a)
  have hI : AnalyticAt ℝ I x := (analytic_fst _).prod analyticAt_const
  have hJ : AnalyticAt ℝ J x :=
    (hF.comp (f := I) hI).prod ((analytic_snd _).sub analyticAt_const)
  have h₀ : J x = (lifted hε hη q a,b) :=
    Prod.ext (hf.self_of_nhds q hz) (add_sub_cancel_left a b)
  rw [← h₀] at hG hg
  refine ⟨G ∘ J,hG.comp hJ,?_⟩
  filter_upwards [hI.continuousAt.tendsto.eventually hf,hJ.continuousAt.tendsto.eventually hg,
    (continuous_snd.tendsto x).eventually (lt_mem_nhds (lt_add_of_pos_right a hb))]
    with p hp hq' ht
  intro r hr
  have hs : Fits (evolveD hε hη r a) (J p).1 := by
    change Fits _ (F (I p))
    rw [hp r hr]
    exact lifted_fits hε hη _ ha
  change G (J p) = _
  rw [hq' _ hs]
  change lifted hε hη (evolveD hε hη r a) (p.2-a) = _
  rw [← lifted_add hε hη r ha.le (sub_pos.mpr ht),add_sub_cancel]

variable (hε hη)

theorem compact_radius {K : Set LiftSpace} (hK : IsCompact K) (d : ℝ) :
    ∃ r > 0, ∀ t ∈ Ioo (0:ℝ) r, ∀ z ∈ K, ∀ q : D d, Fits q z → Patch hε hη d z t := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ w ∈ K, 0 < t → ∀ q : D d, Fits q w → Patch hε hη d w t := by
    apply hK.eventually_forall_of_forall_eventually
    intro w _
    have hs : Continuous (Prod.swap : ℝ × LiftSpace → LiftSpace × ℝ) := continuous_swap
    exact (hs.tendsto (0,w)).eventually (local_patch hε hη w d)
  obtain ⟨r,hr,hh'⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨r,hr,fun t ht w hw => hh' (y := t) ?_ w hw ht.1⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_pos ht.1] using ht.2

theorem regular_action (d : ℝ) : RegularAction hε hη d := by
  intro q z hz T hT
  let S := joint hε hη q z
  have hk : IsCompact (S '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn ((joint_cont hε hη hz).mono Icc_subset_Ici_self)
  obtain ⟨r,hr,hh⟩ := compact_radius hε hη hk d
  obtain ⟨N,hN⟩ := exists_nat_gt (T/r)
  have hn : 0 < (N:ℝ) := (div_pos hT hr).trans hN
  let s := T/N
  have hs : 0 < s := div_pos hT hn
  have hu : s ∈ Ioo (0:ℝ) r := ⟨hs,(div_lt_iff₀ hn).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hN)⟩
  have hstep (t : ℝ) (ht : t ∈ Icc 0 T) :
      Patch hε hη d (S t) s :=
    hh s hu _ ⟨t,ht,rfl⟩ _ (joint_fits hε hη hz ht.1)
  have hbase : Patch hε hη d z s := by
    simpa only [S,joint_zero] using hstep 0 ⟨le_rfl,hT.le⟩
  have hmany (n : ℕ) (hp : 0 < n) (hb : (n:ℝ)*s ≤ T) :
      Patch hε hη d z ((n:ℝ)*s) := by
    induction n with
    | zero => exact False.elim ((lt_irrefl 0) hp)
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hb ⊢
      by_cases hn' : n = 0
      · simpa [hn'] using hbase
      have ha : 0 < (n:ℝ)*s := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn') hs
      have hb' := (le_add_of_nonneg_right hs.le).trans hb
      have hf := hstep _ ⟨ha.le,hb'⟩
      rw [show S ((n:ℝ)*s) = lifted hε hη q ((n:ℝ)*s) from joint_pos hε hη _ _ ha] at hf
      exact Patch.append hz ha hs (ih (Nat.pos_of_ne_zero hn') hb') hf
  have he : (N:ℝ)*s = T := mul_div_cancel₀ _ hn.ne'
  simpa only [he] using hmany N (by exact_mod_cast hn) he.le

theorem physical_transverse (d : ℝ) :
    transverse (evolveX (d := d) hε hη) :=
  (regular_action hε hη d).transverse

end FieldCone
end PeriodicFronts
