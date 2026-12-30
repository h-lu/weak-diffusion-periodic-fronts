module
public import Solutions.SmoothStrips
public import Solutions.Balance
public import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Joint regularity from the spatial hierarchy and the two scalar balance laws
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {ε η d : ℝ} {A : ℝ → ℝ} {u v w : ST} {n m : ℕ}

def twoPartials (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem twoPartials_apply (a b : ℝ) (z : ℝ × ℝ) : twoPartials a b z = a*z.1 + b*z.2 := rfl

theorem real_span (a : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ a = a • ContinuousLinearMap.id ℝ ℝ := by
  exact ContinuousLinearMap.ext fun x => mul_comm x a

theorem strict_of_partials {p : ℝ × ℝ}
    (ht : ∀ᶠ z : ℝ × ℝ in 𝓝 p, HasDerivAt (fun r => u r z.2) (v z.1 z.2) z.1)
    (hx : ∀ᶠ z : ℝ × ℝ in 𝓝 p, HasDerivAt (u z.1) (w z.1 z.2) z.2)
    (h₁ : ContinuousAt (Function.uncurry v) p) (h₂ : ContinuousAt (Function.uncurry w) p) :
    HasStrictFDerivAt (Function.uncurry u) (twoPartials (v p.1 p.2) (w p.1 p.2)) p := by
  have hd := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := u)
    (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (v t x))
    (f₂ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (w t x))
    (ht.mono fun _ h => h.hasFDerivAt) (hx.mono fun _ h => h.hasFDerivAt)
    (by simp only [real_span]; exact h₁.smul continuousAt_const)
    (by simp only [real_span]; exact h₂.smul continuousAt_const)
  convert hd using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg₂ (· + ·) (mul_comm _ z.1) (mul_comm _ z.2)

theorem contDiffOn_of_partials {S : Set (ℝ × ℝ)} (hs : IsOpen S)
    (ht : ∀ z ∈ S, HasDerivAt (fun r => u r z.2) (v z.1 z.2) z.1)
    (hx : ∀ z ∈ S, HasDerivAt (u z.1) (w z.1 z.2) z.2)
    (h₁ : ContDiffOn ℝ (n:ℕ∞ω) (Function.uncurry v) S)
    (h₂ : ContDiffOn ℝ (n:ℕ∞ω) (Function.uncurry w) S) :
    ContDiffOn ℝ ((n+1:ℕ):ℕ∞ω) (Function.uncurry u) S := by
  have hd (p : ℝ × ℝ) (hp : p ∈ S) := strict_of_partials (u := u) (p := p)
    (v := v) (w := w) (eventually_of_mem (hs.mem_nhds hp) ht)
    (eventually_of_mem (hs.mem_nhds hp) hx) (h₁.continuousOn.continuousAt (hs.mem_nhds hp))
    (h₂.continuousOn.continuousAt (hs.mem_nhds hp))
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun p hp => (hd p hp).hasFDerivAt.differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact ((h₁.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (h₂.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
    fun p hp => (hd p hp).hasFDerivAt.fderiv

theorem contDiffOn_of_time_deriv {I : Set ℝ} {f g : ℝ → ℝ} (hs : IsOpen I)
    (ht : ∀ t ∈ I, HasDerivAt f (g t) t) (hg : ContDiffOn ℝ (n:ℕ∞ω) g I) :
    ContDiffOn ℝ ((n+1:ℕ):ℕ∞ω) f I := by
  rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun t h => (ht t h).differentiableAt.differentiableWithinAt,by simp,
    hg.congr fun t h => (ht t h).deriv⟩

abbrev forwardStrip := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)

theorem SpacePolynomial.joint (h : SpacePolynomial A u n v)
    (hA : ContDiffOn ℝ (m:ℕ∞ω) A (Ioi 0))
    (hu : ∀ j, ContDiffOn ℝ (m:ℕ∞ω) (Function.uncurry (spaceJet u j)) forwardStrip) :
    ContDiffOn ℝ (m:ℕ∞ω) (Function.uncurry v) forwardStrip := by
  induction h with
  | const => exact contDiffOn_const
  | field => exact hA.comp contDiffOn_fst (fun _ h => h.1)
  | coord => exact hu _
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb

theorem SmoothStrips.joint_succ (h : SmoothStrips ε A u) (hε : 0 < ε)
    (hA : ContDiffOn ℝ (m:ℕ∞ω) A (Ioi 0))
    (hu : ∀ j, ContDiffOn ℝ (m:ℕ∞ω) (Function.uncurry (spaceJet u j)) forwardStrip)
    (j : ℕ) : ContDiffOn ℝ ((m+1:ℕ):ℕ∞ω) (Function.uncurry (spaceJet u j)) forwardStrip := by
  obtain ⟨g,hg,hd⟩ := h.time hε hA.continuousOn j
  exact contDiffOn_of_partials (isOpen_Ioi.prod isOpen_univ)
    (fun z hz => hd _ hz.1 z.2) (fun z hz => h.dx j _ hz.1 z.2) (hg.joint hA hu) (hu (j+1))


theorem evolve_joint_order (hε : 0 < ε) (hη : 0 < η) (q : D d) (m : ℕ) :
    ContDiffOn ℝ (m:ℕ∞ω) (fun t => field (evolveD hε hη q t)) (Ioi 0) ∧
    ContDiffOn ℝ (m:ℕ∞ω) (fun t => observe (evolveD hε hη q t)) (Ioi 0) ∧
    ∀ j, ContDiffOn ℝ (m:ℕ∞ω) (Function.uncurry (spaceJet (evolveN hε hη q) j))
      forwardStrip := by
  have h := evolveN_smoothStrips hε hη q
  induction m with
  | zero =>
    have hy := (evolveD_mild hε hη q).2.1.mono Ioi_subset_Ici_self
    exact ⟨contDiffOn_zero.mpr ((continuous_field d).comp_continuousOn hy),
      contDiffOn_zero.mpr ((continuous_observe d).comp_continuousOn hy),
      fun j => contDiffOn_zero.mpr (h.strips j).cont⟩
  | succ m ih =>
    obtain ⟨he,hs,hn⟩ := ih
    have ha : ContDiffOn ℝ (m:ℕ∞ω) (amplitude hε hη q) (Ioi 0) := contDiffOn_const.mul he
    refine ⟨?_,?_,h.joint_succ hε ha hn⟩
    · apply contDiffOn_of_time_deriv (n := m) (g := fun t => feedback (evolveD hε hη q t) / η)
        isOpen_Ioi (fun _ ht => evolveD_field_deriv hε hη q ht)
      have hr : ContDiff ℝ (m:ℕ∞ω) R := by unfold R; fun_prop
      exact (contDiffOn_const.mul ((hr.comp_contDiffOn he).sub hs)).div_const _
    · have hv (j : ℕ) : ContDiffOn ℝ (m:ℕ∞ω)
          (fun t => spaceJet (evolveN hε hη q) j t 0) (Ioi 0) :=
        (hn j).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ht => ⟨ht,mem_univ _⟩
      have hc := ((((contDiffOn_const (c := 4)).mul ha).mul (hv 0)).mul
        ((contDiffOn_const (c := 1)).sub (hv 0))).add
          ((contDiffOn_const (c := 4*ε)).mul (hv 1))
      exact contDiffOn_of_time_deriv isOpen_Ioi (fun _ ht => observation_deriv hε hη q ht) hc

theorem evolveN_joint (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ContDiffOn ℝ ∞ (Function.uncurry (evolveN hε hη q)) forwardStrip :=
  contDiffOn_infty.mpr fun m => (evolve_joint_order hε hη q m).2.2 0

theorem field_smooth (hε : 0 < ε) (hη : 0 < η) (q : D d) :
    ContDiffOn ℝ ∞ (fun t => field (evolveD hε hη q t)) (Ioi 0) :=
  contDiffOn_infty.mpr fun m => (evolve_joint_order hε hη q m).1

end PeriodicFronts
