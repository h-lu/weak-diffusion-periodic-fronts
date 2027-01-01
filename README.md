# Mass thresholds and periodic fronts in a viscous conservation law with relaxation feedback

[![Lean formal verification](https://github.com/h-lu/weak-diffusion-periodic-fronts/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/weak-diffusion-periodic-fronts/actions/runs/52758384838)

**Formalization scope:** Theorems 1.2 and 1.3: official pass; Lean and Con-Ron accepted, with non-blocking NanoDa stack-overflow advisories (not three-kernel acceptance). [official run](https://github.com/h-lu/weak-diffusion-periodic-fronts/actions/runs/52758384838).

**Haibo Lu** · Shanghai Institute of Technology · 27 December 2026

[Full paper (56 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction](REPRODUCE.md) · [License](PAPER-LICENSE.md)



## Origin of the problem and why it matters

In experiments on dusty plasmas, a particle-depleted region can oscillate periodically. Transport moves the particles, diffusion smooths the density front, and a global field responds to the distribution of particles. These ingredients motivate a nonlocal PDE–ODE system in which a spatial density profile interacts with a fast relaxation oscillator. The model is an idealization, not a quantitative plasma simulation.

The precise starting point is Julien Barré, Nils Berglund and Hiroshi Horii, [*Diffusion stabilises time-periodic solutions in conservation laws coupled to a relaxation oscillator*](https://arxiv.org/abs/2607.24994), version 2 of 19 September 2026. Their [Introduction and §2.2](https://arxiv.org/html/2607.24994v2#S2) explain a striking degeneracy: in the inviscid limit, infinitely many distinct spatial profiles execute relaxation oscillations. Small diffusion can remove this freedom. Their Theorem 2.7 establishes an isolated stable periodic front with symmetry and slope restrictions, and a logarithmic relation between the small parameters. The [discussion immediately after Theorem 2.7](https://arxiv.org/html/2607.24994v2#S2.SS3) leaves global uniqueness, longer periods and nonsymmetric or nonmonotone data unresolved.

**This paper asks whether the concrete cubic feedback model has a complete global selection law.** Does small diffusion select exactly one oscillation from *all* physically admissible profiles, or can the conserved mass prevent oscillation? What topology and decay rate are actually correct on the entire real line?

These questions matter beyond the local existence of a limit cycle. A spatially distributed system has infinitely many shape degrees of freedom and distant tails that can influence its scalar feedback. A local return map cannot, by itself, decide whether another orbit makes several circuits or whether an initially tiny Sobolev perturbation changes the observation substantially.

## The PDE–ODE model and feedback mechanism

The density is n(t,x), the scalar field is E(t), and s(t) measures the density to the left of the observation point x = 0. The viscosity ε and the time-scale ratio η are positive and small. The field reverses the direction of transport, so the front alternately sharpens and broadens. For this paper the feedback law is the cubic used by Barré–Berglund–Horii in their §3 and Figure 2, after the change of variables in equations (1.1)–(1.2) of the manuscript.

<img src="docs/model.svg" alt="Coupled model: n_t = F(E) derivative_x[n(1-n)] + epsilon n_xx; eta E_dot = 15(R(E)-s); s = 4 integral from minus infinity to 0 of n; F(E)=7E; R(E)=2.9+3(E+0.06)-10(E+0.06)^3." width="590">

The conserved excess −d fixes the mass class. The observation has a strict lower bound S at positive times; sₗ is the lower fold of the cubic and s₀ is its value at zero field.

<img src="docs/mass-threshold.svg" alt="Physical bounds 0 ≤ n ≤ 1; far-field values 0 and 1. Integral of n minus Heaviside equals −d; S=4 max(−d,0), s(t)>S; s_l=2.9−2/sqrt(10), s_0=R(0)." width="455">

<p align="center"><img src="docs/singular-circuit.svg" alt="The cubic slow-fast singular circuit, two attracting outer branches connected by fast jumps at the upper and lower fold." width="680"></p>

*Figure 1 of the paper: the slow motion follows the two outer branches and fast jumps connect them. If the admissible observation cannot descend below the lower fold, a complete circuit is obstructed.*

## Main results

### Theorem 1.2 — exact threshold and global dynamics

For every fixed mass class −d, sufficiently small **independent** positive values of ε and η give the following classification. In particular, no relation of the form η = O(1/log(1/ε)) is required.

| Admissible observation range | Number of equilibria | Nonconstant periodic orbits (up to phase) |
|:---|:---:|:---:|
| S < sₗ (below the lower fold) | 1 | **1** |
| sₗ ≤ S < s₀ | 3 | 0 |
| S ≥ s₀ | 1 | 0 |

All physical initial data with integrable tails generate global solutions. Each solution approaches an equilibrium or the periodic orbit. When it exists, the periodic orbit is unique up to time translation, has an open dense basin, and is strictly increasing and symmetric about the mass-determined center. Its least period consists of one circuit and has a finite positive limit as both small parameters tend to zero. Thus the theorem rules out longer periodic cycles, not just extra fixed points of a local return map.

The exact threshold for a mass center to the left of the observation point is d = −sₗ/4. At equality there is no nonconstant periodic orbit.

[Read the precise theorem on page 2](paper.pdf#page=2).

### Theorem 1.3 — sharp decay and the correct stability topology

A perturbation of the periodic front consists of a density difference h and field difference e. The physical norm includes a spatial moment of h in addition to the usual Sobolev norm and scalar field difference. For each fixed admissible pair of small parameters, the theorem gives a sharp uniform decay estimate on small mass-preserving physical perturbation balls.

<img src="docs/sharp-decay.svg" alt="Weighted norm combines H² and field difference with p-th absolute moment. Upper bound on orbital distance C_p(1+t)^(-p) times the weighted norm; matching supremum lower bound c_p delta(1+t)^(-p) in H² times scalar field norm." width="510">

For every moment order p ≥ 0, the upper and lower bounds match in their power of time; the lower bound is valid even in the weaker Sobolev-and-field metric. A fixed perturbation decays little-oh at its moment order. A finite first moment ensures convergence with a limiting temporal phase, while an exponentially localized perturbation converges exponentially.

The key qualitative result is that **the periodic front is Lyapunov unstable in H² × ℝ alone**. A sufficiently broad far-field perturbation can have small H² norm but significant mass, thereby changing the nonlocal feedback. The integral tail control is therefore a mathematical necessity, not merely a technical preference for proving exponential stability.

[Read the matching estimates and quantified lower bound on page 3](paper.pdf#page=3).

## How the proof works

| Stage | Mathematical obstacle addressed | Manuscript |
|:---|:---|:---|
| Global reduction | Nonsymmetric, nonmonotone data may produce complicated shape evolution | §§2–3: scalar comparison, conservation and tightness |
| Orbit construction | A complete relaxation cycle must cross both folds | §4: return and compact arrival-set argument |
| Global uniqueness | Arbitrary sequences of returns can contain multiple circuits | §§5–8: complete limiting shapes, dissipation and moving observation |
| Stability and basins | Unobserved tails need not be small in mass | §§9–10: weighted contraction, tail absorption and equilibrium manifolds |

Proposition 7.4 uses rigorous directed interval arithmetic to control a moving observation boundary near the mass threshold. Appendix A specifies the inequalities and computations. The resulting argument concerns the whole-line PDE itself, not a finite-dimensional truncation.

## What is established, and scope

The paper resolves the global periodic-orbit-selection and sharp stability questions for the specified cubic feedback law, at each fixed conserved mass. The parameter bounds depend on the mass class. The result does not assert a uniform near-threshold law while mass varies, and changing the feedback law can change the dynamical picture.

## Files and reproduction

- [paper.pdf](paper.pdf): final reviewed manuscript.
- [paper.tex](paper.tex), [manuscript/](manuscript/), [figures/](figures/): complete mathematical text and figure sources.
- [scripts/](scripts/), [notes/](notes/), [evidence/](evidence/), [checks/](checks/): interval-arithmetic programs and certificate records.
- [REPRODUCE.md](REPRODUCE.md): build and arithmetic replay instructions.
- [docs/](docs/): vector-rendered equations and Figure 1 from the manuscript, with source.

The manuscript and computational evidence have completed independent mathematical and reproducibility review. The exact finite-cover checks and reused evidence are documented in the reproduction guide.

## Citation

Haibo Lu, *Mass thresholds and periodic fronts in a viscous conservation law with relaxation feedback*, preprint, 2026.

The manuscript includes its AI-use disclosure. Manuscript and original figures are licensed under [CC BY 4.0](PAPER-LICENSE.md).

## Lean formalization

Both original principal theorems (1.2, exact global classification and period limit; 1.3, stability and sharpness) have closed [Lean proofs](formalization/README.md). The frozen theorem types and proof dependencies were independently checked after a clean source rebuild. Con-Ron accepted 70,597 declarations for each exact target export in verified mode. The [official verification workflow](https://github.com/h-lu/weak-diffusion-periodic-fronts/actions/workflows/lean.yml) provides separate protected-verifier status; no registry acceptance is implied. Original Lean code is [Apache-2.0](LICENSE), and the [license scope](LICENSE-SCOPE.md) preserves the unchanged paper and third-party terms.
