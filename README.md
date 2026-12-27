# Mass thresholds and periodic fronts in a viscous conservation law with relaxation feedback

**Haibo Lu** · Shanghai Institute of Technology · 27 December 2026

[Read the 56-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction notes](REPRODUCE.md) · [License](LICENSE.md)

## The mathematical problem

Without diffusion, a conservation law coupled to a relaxation oscillator can possess an infinite-dimensional family of periodic fronts. Does arbitrarily weak diffusion select one orbit? Does the selection persist for general, nonsymmetric initial profiles, or can longer periods and other persistent dynamics survive?

The paper answers these questions for the whole-line cubic-feedback model of Barré, Berglund and Horii ([arXiv:2607.24994v2, Theorem 2.7](https://arxiv.org/html/2607.24994v2#S2.SS3)). Their local periodic-orbit result motivates a global classification and a sharp stability analysis in the physical function spaces.

## Model

The density $n(t,x)$ and scalar field $E(t)$ satisfy

$$
\partial_t n = F(E)\partial_x[n(1-n)] + \varepsilon\partial_{xx}n,
\qquad
s(t)=4\int_{-\infty}^{0}n(t,x)\,dx.
$$

$$
\eta\dot E=\beta(R(E)-s),\quad
F(E)=7E,\quad\beta=15,
$$

$$
R(E)=2.9+3(E+0.06)-10(E+0.06)^3.
$$

The far-field states are 0 and 1. For the Heaviside reference $H_0=\mathbf{1}_{x>0}$, fix the conserved excess

$$
\int_{\mathbb R}(n-H_0)\,dx=-d.
$$

Conservation and physical bounds imply that the observation is strictly larger than $S=4\max(-d,0)$ at positive time. Let

$$
s_l=2.9-\frac{2}{\sqrt{10}},\qquad s_0=R(0).
$$

## Main results

### Theorem 1.2 — exact mass threshold and global orbit classification

For each fixed excess $-d$, there are positive bounds $\varepsilon_d,\eta_d$ such that every pair $0<\varepsilon<\varepsilon_d$ and $0<\eta<\eta_d$ is admissible, independently of their relative size.

| Mass regime | Equilibria | Nonconstant periodic orbits (up to phase) |
|:--|:--:|:--:|
| $S<s_l$ | 1 | 1 |
| $s_l\le S<s_0$ | 3 | 0 |
| $S\ge s_0$ | 1 | 0 |

Every physical initial datum with integrable tails generates a global solution and approaches an equilibrium or the unique periodic orbit. When the orbit exists, its basin is open and dense, its profiles are strictly increasing and symmetric about the mass-determined center, and its least period consists of exactly one circuit. In particular, the proof excludes multiple-circuit periodic solutions rather than merely establishing local isolation.

[Theorem and circuit diagram (p. 2)](paper.pdf#page=2).

### Theorem 1.3 — sharp stability and decay

Let the periodic orbit be $\mathcal O$ and write the initial perturbation as $(h,e)$. The physical perturbation norm combines $H^2$, the field difference and a weighted integral:

$$
\|(h,e)\|_{[p]}=\|h\|_{H^2}+|e|+
\int_{\mathbb R}(1+|x-d|)^p|h(x)|\,dx.
$$

For each fixed admissible pair of parameters, the optimal uniform decay over small balls with an absolute moment of order $p\ge0$ is

$$
\operatorname{dist}(Y(t),\mathcal O)=O((1+t)^{-p}).
$$

The matching lower bound holds even when distance is measured in the weaker $H^2\times\mathbb R$ norm. Each fixed perturbation has little-oh decay at its moment order, a finite first moment gives a limiting phase, and exponentially localized perturbations decay exponentially. By contrast, the orbit is Lyapunov unstable in $H^2\times\mathbb R$ alone: distant tail mass can alter the feedback observation while remaining small in this norm.

[Theorem and tail estimate (p. 3)](paper.pdf#page=3).

## Proof structure

1. Scalar comparison and equal-excess tightness reduce general physical limit sets to symmetric monotone fronts.
2. Fold passage and a compact arrival-set argument establish existence.
3. Dissipation estimates for complete sequences of returns, including a moving observation point near the mass threshold, eliminate longer periods. Proposition 7.4 uses directed interval bounds.
4. Weighted return contraction and an independent tail-absorption estimate give the sharp physical-space stability laws and classify basins.

The source model is kept fixed. Small-parameter bounds depend on the conserved mass; the result is not a uniform near-threshold law for varying mass or a classification of arbitrary feedback functions.

## Files and reproduction

- `paper.pdf`: final reviewed manuscript, with the original three vector figures.
- `paper.tex`, `manuscript/`, `figures/`: complete mathematical LaTeX source.
- `scripts/`, `notes/`, `evidence/`, `checks/`: interval-arithmetic code and selected mathematical certificate records.
- [Reproduction guide](REPRODUCE.md): building the manuscript and replaying the arithmetic checks.

The final manuscript has passed independent mathematical and reproducibility review. The detailed finite-cover evidence is distinct from a formal Lean proof; computational coverage and reuse are described in the reproduction guide.

## Citation

Haibo Lu, *Mass thresholds and periodic fronts in a viscous conservation law with relaxation feedback*, preprint, 2026.

The manuscript includes its AI-use disclosure. Paper and original figures are available under CC BY 4.0; see [license terms](LICENSE.md).
