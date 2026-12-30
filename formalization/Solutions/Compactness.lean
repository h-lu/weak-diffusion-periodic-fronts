module
public import Solutions.LimitShape
import Mathlib.Tactic.Linarith

/-!
# Compactness and strict rigidity of all complete limit trajectories
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t : ℝ} {q : D d} {U : Evolution d} {x : X d}

theorem positive_slope_somewhere {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hl : Tendsto f atBot (𝓝 0)) (hr : Tendsto f atTop (𝓝 1)) :
    ∃ y, 0 < deriv f y := by
  by_contra! hh
  have ha := antitone_of_deriv_nonpos hf hh
  obtain ⟨a,ha₁,ha₂⟩ := ((hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).and
    (eventually_le_atBot 0)).exists
  obtain ⟨b,hb₁,hb₂⟩ := ((hr.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).and
    (eventually_ge_atTop 0)).exists
  exact (ha (ha₂.trans hb₂)).not_gt (ha₁.trans hb₁)

theorem Plan.Flow.omega_rigid (h : Flow ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hc : IsCompact (closure (U q '' Ici 1))) (hx : x ∈ Plan.omega U q) :
    Rigid x := by
  obtain ⟨y,hy,he⟩ := h.omega_back hc hx one_pos
  have hz := (evolveD_mild hε hη (base y)).prescribed
  let n := scalarN ε (evolveD hε hη (base y))
  have hn : SpatialRegular n := hz.regular hε
  have hv (t : ℝ) (ht : 0 < t) : n t =ᵐ[volume] density (base (U (base y) t)) := by
    rw [h.base_positive hε hη _ ht]
    exact hz.version hε ht
  have hs (t : ℝ) (ht : 0 < t) := h.omega_shape hε hη (h.omega_forward hy ht.le)
    (hn.contDiff ht).continuous (hv _ ht)
  rw [← he]
  refine ⟨n 1,hv _ one_pos,hn.contDiff one_pos,(hs _ one_pos).2.1,?_,
    fun _ hpos => (hs _ one_pos).right ((hn.contDiff one_pos).differentiable (by norm_num)) hpos⟩
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨hl,hr⟩ := (hz.hasProfile hε).ends hn h₀
  obtain ⟨w,hw⟩ := positive_slope_somewhere ((hn.contDiff h₀).differentiable (by norm_num)) hl hr
  obtain ⟨M,C,_,_,hd⟩ := hz.slope_linear hε one_pos
  exact linear_strict hε h₀ (by norm_num : (1:ℝ)/2 < 1) hn.one
    (fun _ ht => hd _ ⟨h₀.trans ht.1,ht.2⟩)
    (fun _ ht _ => (hs _ (h₀.trans_le ht.1)).1.deriv_nonneg) hw

theorem compactness_goal : CompactnessGoal := by
  intro d ε η hε hη U h q
  have hc := h.precompact hε hη q one_pos
  refine ⟨hc,omega_compact hc,omega_connected hc (h.1 q).1.2.1.1,?_⟩
  intro x hx
  obtain ⟨Y,hY,hy,he⟩ := h.omega_path hc hx
  exact ⟨Y,⟨hY.classical h,fun t => ⟨hy t,h.omega_rigid hε hη hc (hy t)⟩⟩,he⟩

theorem dynamics (d : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    Dynamics ε η (evolveX (d := d) hε hη) :=
  ⟨physical_flow d hε hη,compactness_goal d _ _ hε hη _ (physical_flow d hε hη)⟩

theorem RegularPeriodic.rigid {Φ : ℝ → X d}
    (hΦ : RegularPeriodic ε η Φ) (hε : 0 < ε) (hη : 0 < η) (t : ℝ) : Rigid (Φ t) := by
  have h := physical_flow d hε hη
  exact h.omega_rigid hε hη (h.precompact hε hη (base (Φ 0)) one_pos)
    (by rw [h.omega_periodic hΦ]; exact mem_range_self _)

theorem RegularPeriodic.frontShape {Φ : ℝ → X d}
    (hΦ : RegularPeriodic ε η Φ) (hε : 0 < ε) (hη : 0 < η) : FrontShape Φ := by
  intro t
  obtain ⟨n,hv,hd,hs,hp,_⟩ := hΦ.rigid hε hη t
  exact ⟨n,hd.continuous,hv,strictMono_of_deriv_pos hp,hs⟩

end PeriodicFronts
