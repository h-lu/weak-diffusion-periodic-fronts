module
public import Solutions.OneCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Assigning a common passage window to all constructed periodic solutions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {r r' L a b c T j l : ℝ} {E s : ℝ → ℝ} {W : Window}

theorem GateRun.common_end (h : GateRun E s j l a b r) (h' : GateRun E s j l a c r') :
    b = c := by
  rcases lt_trichotomy b c with he|he|he
  · exact False.elim ((h'.first b ⟨h.later.le,he⟩).ne h.endpoint)
  · exact he
  exact False.elim ((h.first c ⟨h'.later.le,he⟩).ne h'.endpoint)

theorem ClosedTurn.refine_sections (h : ClosedTurn ε η Y T) (hp : Passages ε η r L Y) :
    ∃ b, ToRight Y 0 b r ∧ ToLeft Y b T r ∧ b-0 ≤ L ∧ T-b ≤ L := by
  obtain ⟨_,b,hl,hr⟩ := h.sections
  obtain ⟨a,ha,h₁⟩ := hp.from_left h.start
  obtain rfl := hl.common_end ha
  obtain ⟨c,hc,h₂⟩ := hp.from_right ha.endpoint
  have h' := hr.common_end hc
  subst c
  exact ⟨_,ha,hc,h₁,h₂⟩

theorem ClosedTurn.turn (h : ClosedTurn ε η Y T) (hp : Passages ε η r L Y)
    (hshort : W.short ≤ 1/40) (hlong : L ≤ W.long) (herr : 20*r ≤ W.error ε η) :
    ∃ a b, Turn W ε η Y a b (a+T) := by
  obtain ⟨b,hl,hr,h₁,h₂⟩ := h.refine_sections hp
  have he := h.periodic 0
  rw [zero_add] at he
  have hd : deriv (electric Y) 0 < 0 :=
    (h.classical.equal_field_deriv he).symm.trans_lt (hr.left_transverse h.classical)
  have hs : |sensor Y 0-sHigh| ≤ 20*r := by
    have he' : sensor Y 0 = sensor Y T := congrArg (fun p => observe (base p)) he.symm
    rw [he']
    exact hr.left_close
  have ha := hl.duration hp.doors hp.fast (hp.modulus _ _ hl.later.le)
    (by linarith only [(abs_le.mp hs).1,band_width])
  have hb := hr.duration hp.doors hp.fast (by
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact hp.modulus _ _ hr.later.le) (by
      rw [Pi.neg_apply]
      linarith only [(abs_le.mp hl.close).2,band_width])
  refine ⟨0,b,?_⟩
  rw [zero_add]
  exact ⟨⟨hshort.trans ha,h₁.trans hlong⟩,⟨hshort.trans hb,h₂.trans hlong⟩,
    h.start,hd,hl.endpoint,hl.transverse,hr.left_eq,hr.left_transverse h.classical,
    fun _ ht => hl.first _ (Ioo_subset_Ico_self ht),
    fun _ ht => hr.left_first (Ioo_subset_Ico_self ht),
    hs.trans herr,hl.close.trans herr,hr.left_close.trans herr⟩

theorem ClosedTurn.first_return (h : ClosedTurn ε η Y T) (hε : 0 < ε) (hη : 0 < η)
    (hp : ∀ Z, CompleteIn ε η (range Y) Z → Passages ε η r L Z)
    (hshort : W.short ≤ 1/40) (hlong : L ≤ W.long) (herr : 20*r ≤ W.error ε η) :
    FirstReturn W ε η Y T := by
  have hi := h.invariant hε hη
  have hy := h.complete hε hη
  have hv := hp Y hy
  refine ⟨h.orbit,?_,h.least,h.circuit,h.turn hv hshort hlong herr⟩
  obtain ⟨b,hl,hr,_,_⟩ := h.refine_sections hv
  have ha : LeftArrival Y r T := ⟨b,hl.endpoint,hr⟩
  have hm : range Y ⊆ soonLeft hi.visc hi.relax (range Y) L := by
    intro p hx
    rw [← h.periodic.image_Icc h.positive T] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact hi.soon_future hy hv ha hu.1
  have hs (Z : ℝ → X d) (hz : CompleteIn ε η (range Y) Z) :
      Visits W ε η Z := (hp Z hz).visits (hi.soon_past hz hm) hshort hlong herr
  unfold Alternating
  rw [hi.compact.isClosed.closure_eq]
  refine ⟨hi.compact,hy,hs Y hy,?_⟩
  intro p hp'
  obtain ⟨Z,hz,he⟩ := hi.through _ hp'
  exact ⟨Z,hz,he,hs Z hz⟩

end PeriodicFronts

