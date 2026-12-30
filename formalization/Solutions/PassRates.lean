module
public import Solutions.PassTwin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two exact derivative formulas for the matched time
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}
variable {j o : ℝ}

def gapX (U T : Arc) (f : ℝ → ℝ) (t : ℝ) := T.x (f t)-U.x t
def gapZ (U T : Arc) (f : ℝ → ℝ) (t : ℝ) := T.z (f t)-U.z t

namespace Pair
variable (p' : Pair m η U T a b c e j o f)
include p'

theorem dleft (ht : t ∈ Ioo U.start a) : HasDerivAt f
    ((U.v t/U.rise a)/(T.v (f t)/T.rise e)) t := by
  have hc := p'.ca (show t ∈ Ioo U.start U.stop from ⟨ht.1,ht.2.trans p'.fst.time.2⟩)
  refine HasDerivAt.of_comp_left hc (p'.snd.dphase _) (p'.fst.dphase t)
    (p'.snd.phase_pos (p'.before (Ioo_subset_Icc_self ht))).ne' ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact p'.phase _ hs

theorem dleft_eq (ht : t ∈ Ioo U.start a) :
    deriv f t*(U.rise a*T.v (f t)) = T.rise e*U.v t := by
  have h₁ := p'.fst.rise_pos
  have h₂ := p'.snd.rise_pos
  have h₃ := p'.snd.pos.trans_le (p'.snd.speed (p'.before (Ioo_subset_Icc_self ht)))
  rw [(p'.dleft ht).deriv]
  field_simp

theorem dright (ht : t ∈ Ioo a U.stop) :
    HasDerivAt f (U.h t/T.h (f t)) t := by
  have hc := p'.ca (show t ∈ Ioo U.start U.stop from ⟨p'.fst.time.1.trans ht.1,ht.2⟩)
  have hp := p'.snd.h_pos (p'.after (Ioo_subset_Icc_self ht))
  have hη := p'.fst.relax
  have he : T.x ∘ f =ᶠ[𝓝 t] U.x := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact p'.field _ hs
  refine (HasDerivAt.of_comp_left hc (p'.snd.dx _) (p'.fst.dx t)
    (div_pos hp (by positivity)).ne' he).congr_deriv ?_
  field_simp

theorem dpos (ht : t ∈ Ioo U.start U.stop) (hne : t ≠ a) :
    DifferentiableAt ℝ f t ∧ 0 < deriv f t := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hd := p'.dleft ⟨ht.1,h⟩
    rw [hd.deriv]
    have hi : t ∈ Icc U.start a := ⟨ht.1.le,h.le⟩
    exact ⟨hd.differentiableAt,div_pos (p'.fst.phase_pos hi) (p'.snd.phase_pos (p'.before hi))⟩
  have hd := p'.dright ⟨h,ht.2⟩
  rw [hd.deriv]
  have hi : t ∈ Icc a U.stop := ⟨h.le,ht.2.le⟩
  exact ⟨hd.differentiableAt,div_pos (p'.fst.h_pos hi) (p'.snd.h_pos (p'.after hi))⟩

theorem gapX_cont : ContinuousOn (gapX U T f) (Icc U.start U.stop) :=
  (p'.snd.cx.comp_continuousOn p'.cont).sub p'.fst.cx.continuousOn

theorem gapZ_cont : ContinuousOn (gapZ U T f) (Icc U.start U.stop) :=
  (p'.snd.cz.comp_continuousOn p'.cont).sub p'.fst.cz.continuousOn

theorem dgapX (ht : t ∈ Ioo U.start a) :
    HasDerivAt (gapX U T f)
      ((gapZ U T f t - sec (T.x (f t)) (U.x t)*gapX U T f t +
        (deriv f t-1)*T.h (f t))/(5*η)) t := by
  have hf := (p'.dleft ht).differentiableAt.hasDerivAt
  refine (((p'.snd.dx (f t)).comp t hf).sub (p'.fst.dx t)).congr_deriv ?_
  rw [gapZ,gapX,← sec_eq,Arc.h,Arc.h]
  ring

theorem gap_h (ht : t ∈ Icc a U.stop) : T.h (f t)-U.h t = gapZ U T f t := by
  rw [Arc.h,Arc.h,p'.field _ ht,gapZ]
  ring

theorem dright_eq (ht : t ∈ Ioo a U.stop) :
    1-deriv f t = gapZ U T f t/T.h (f t) := by
  have hi := Ioo_subset_Icc_self ht
  have hp := p'.snd.h_pos (p'.after hi)
  rw [(p'.dright ht).deriv,← p'.gap_h hi,sub_div,div_self hp.ne']

theorem dgapZ (ht : t ∈ Ioo a U.stop) :
    HasDerivAt (gapZ U T f) (T.v (f t)-U.v t -
      T.v (f t)*(gapZ U T f t/T.h (f t))) t := by
  have hf := (p'.dright ht).differentiableAt.hasDerivAt
  refine (((p'.snd.dz (f t)).comp t hf).sub (p'.fst.dz t)).congr_deriv ?_
  rw [← p'.dright_eq ht]
  ring

end Pair

end Passage

end PeriodicFronts
