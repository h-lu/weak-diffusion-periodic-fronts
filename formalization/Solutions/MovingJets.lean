module
public import Solutions.StretchedCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial derivatives under fixed smooth changes of variable
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {α : Type*} {l : Filter α} {x : α → ℝ} {y : ℝ}
  {F : α → ℝ → ℝ} {f g b : ℝ → ℝ}

theorem jet_chain_eq (hf : ContDiffAt ℝ ∞ f (g y)) (hg : ContDiffAt ℝ ∞ g y)
    (hb : ContDiffAt ℝ ∞ b y) (n : ℕ) :
    iteratedDeriv (n+1) (fun z => f (g z)*b z) y =
      iteratedDeriv n (fun z => deriv f (g z)*(deriv g z*b z)) y +
      iteratedDeriv n (fun z => f (g z)*deriv b z) y := by
  rw [iteratedDeriv_succ']
  have h₁ := ((smooth_derivAt hf).comp y hg).mul ((smooth_derivAt hg).mul hb)
  have h₂ := (hf.comp y hg).mul (smooth_derivAt hb)
  simp only [Function.comp_apply] at h₁ h₂
  rw [← iteratedDeriv_fun_add (h₁.of_le (by simp : (n:ℕ∞ω) ≤ ∞))
    (h₂.of_le (by simp : (n:ℕ∞ω) ≤ ∞))]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hh : ContDiffAt ℝ 1 f (g y) := hf.of_le (by simp)
  have hh' : ContDiffAt ℝ 1 g y := hg.of_le (by simp)
  have hh'' : ContDiffAt ℝ 1 b y := hb.of_le (by simp)
  filter_upwards [hg.continuousAt.eventually (hh.eventually (by simp)),hh'.eventually (by simp),
    hh''.eventually (by simp)] with z h₁ h₂ h₃
  refine ((((h₁.differentiableAt one_ne_zero).hasDerivAt.comp z
    (h₂.differentiableAt one_ne_zero).hasDerivAt).fun_mul
    (h₃.differentiableAt one_ne_zero).hasDerivAt).congr_deriv ?_).deriv
  simp only [Function.comp_apply,mul_assoc]

theorem jet_change (hx : Tendsto x l (𝓝 y)) (hg : ContDiffAt ℝ ∞ g y)
    (hb : ContDiffAt ℝ ∞ b y) (hF : ∀ᶠ i in l, ContDiffAt ℝ ∞ (F i) (g (x i)))
    (hf : ContDiffAt ℝ ∞ f (g y))
    (h : ∀ n, Tendsto (fun i => iteratedDeriv n (F i) (g (x i))) l
      (𝓝 (iteratedDeriv n f (g y)))) (n : ℕ)
    (hg' : ∀ᶠ i in l, ContDiffAt ℝ ∞ g (x i))
    (hb' : ∀ᶠ i in l, ContDiffAt ℝ ∞ b (x i)) :
    Tendsto (fun i => iteratedDeriv n (fun z => F i (g z)*b z) (x i)) l
      (𝓝 (iteratedDeriv n (fun z => f (g z)*b z) y)) := by
  induction n generalizing F f b with
  | zero =>
    simpa using (h 0).mul (hb.continuousAt.tendsto.comp hx)
  | succ n ih =>
    have h₁ := ih ((smooth_derivAt hg).mul hb)
      (F := fun i => deriv (F i)) (f := deriv f)
      (hF.mono fun _ hi => smooth_derivAt hi) (smooth_derivAt hf)
      (fun m => by simpa only [iteratedDeriv_succ'] using h (m+1))
      ((hg'.and hb').mono fun _ hi => (smooth_derivAt hi.1).mul hi.2)
    have h₂ := ih (smooth_derivAt hb) hF hf h (hb'.mono fun _ hi => smooth_derivAt hi)
    rw [jet_chain_eq hf hg hb n]
    refine (h₁.add h₂).congr' ?_
    filter_upwards [hF,hg',hb'] with i hi hj hk
    exact (jet_chain_eq hi hj hk n).symm


namespace SmoothLimit
variable {U H : ℕ → ST} {u v : ST} {s r : Set ℝ}

theorem change (h : SmoothLimit s U u) (hs : IsOpen s) (hr : IsOpen r)
    (hg : ContDiffOn ℝ ∞ g r) (hb : ContDiffOn ℝ ∞ b r) (hm : MapsTo g r s) :
    SmoothLimit r (fun i t y => U i t (g y)*b y) (fun t y => u t (g y)*b y) := by
  refine ⟨fun i t => ((h.seq i t).comp hg hm).mul hb,
    fun t => ((h.smooth t).comp hg hm).mul hb,?_⟩
  rintro n ⟨t,y⟩ ⟨_,hy⟩
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 (t,y)
  have hn : Tendsto Prod.fst l atTop := tendsto_fst
  have ht : Tendsto (fun z => z.2.1) l (𝓝 t) := continuousAt_fst.tendsto.comp tendsto_snd
  have hx : Tendsto (fun z => z.2.2) l (𝓝 y) := continuousAt_snd.tendsto.comp tendsto_snd
  have he := hx.eventually (hr.eventually_mem hy)
  have hg' := hg.contDiffAt (hr.mem_nhds hy)
  apply jet_change (F := fun z => U z.1 z.2.1) (f := u t) hx hg'
    (hb.contDiffAt (hr.mem_nhds hy)) _ ((h.smooth t).contDiffAt (hs.mem_nhds (hm hy))) _ n
  · exact he.mono fun _ hi => hg.contDiffAt (hr.mem_nhds hi)
  · exact he.mono fun _ hi => hb.contDiffAt (hr.mem_nhds hi)
  · exact he.mono fun _ hi => (h.seq _ _).contDiffAt (hs.mem_nhds (hm hi))
  intro m
  exact (h.jets m).along (x := (t,g y)) ⟨mem_univ _,hm hy⟩ hn
    (ht.prodMk_nhds (hg'.continuousAt.tendsto.comp hx))

theorem congr (h : SmoothLimit s U u) (hs : IsOpen s)
    (h₁ : ∀ i t, EqOn (H i t) (U i t) s) (h₂ : ∀ t, EqOn (v t) (u t) s) :
    SmoothLimit s H v := by
  refine ⟨fun i t => (h.seq _ _).congr (h₁ i t),fun t => (h.smooth _).congr (h₂ t),?_⟩
  rintro n ⟨t,y⟩ hy
  have he := (h.jets n) (t,y) hy
  have hi := (h₂ t).eventuallyEq_of_mem (hs.mem_nhds hy.2)
  change Tendsto _ _ (𝓝 (iteratedDeriv n (v t) y))
  rw [hi.iteratedDeriv_eq n]
  refine he.congr' ?_
  have hr := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (t,y))
  filter_upwards [(continuousAt_snd.tendsto.comp hr).eventually (hs.eventually_mem hy.2)]
    with z hz
  exact ((h₁ z.1 z.2.1).eventuallyEq_of_mem (hs.mem_nhds hz)).symm.iteratedDeriv_eq n

end SmoothLimit
end PeriodicFronts
