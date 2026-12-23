# Reverse Brunn-Minkowski Constant Lower Bound (`C_70a >= 120281 / 100000`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving
a lower bound for [`teorth/optimizationproblems` constant `70a`](https://teorth.github.io/optimizationproblems/constants/70a.html):

```lean
theorem ReverseBrunnMinkowskiLB.reverse_brunn_minkowski_ge (C : ℝ) (hC : AdmissibleRBM C) :
    (120281 : ℝ) / 100000 ≤ C
```

For $n \ge 4$, setting $k = \lfloor n / e \rfloor$, $t = k / n$,
$K = \frac{1 - t}{2}[-1, 1]^n$, and $L = \frac{t (n!)^{1/n}}{2} B_1^n$ (where $B_1^n$ is the cross-polytope)
gives $|K|^{1/n} + |L|^{1/n} = 1$. For any linear map $u : \mathbb{R}^n \to \mathbb{R}^n$
with $|\det u| = 1$, orthogonal prism extrusion, Szász's determinant inequality,
and a quantitative Mehler-stability refinement of Barthe's reverse Brascamp-Lieb
volume bound produce bounds on $C_{70a}$ that tend (as $n \to \infty$) to a value exceeding $120281 / 100000 = 1.20281$.

## Provenance and Prior Bounds

- **Cube-ball Szász–AM–GM reduction**: V. Patankar ([Pat2026], 2026) introduced the
  unimodular Gram-minor Szász–AM–GM bound on cube-ball pairs ($C_{70a} \ge 1.201927$),
  refined by Ricardo Pinho ([Pin2026], 2026) to $1.20194336$ (with cube-ball asymptotic
  limit $\exp(1 / (2e)) \approx 1.20194336847$).
- **Cube–cross-polytope and quantitative Barthe–Mehler stability**: Reid Ryo Kawane
  ([Kaw2026-70a], 2026, `doi:10.5281/zenodo.25373392`) introduced the cube–cross-polytope
  construction and quantitative reverse Brascamp-Lieb stability refinement proving
  $C_{70a} > 1.2028^*$. This formalization adapts the mathematical cube–cross-polytope and
  Barthe–Mehler strategy independently into Mathlib v4.36.0 (no Lean code copied),
  using a four-integral Gaussian moment enclosure (`B4`) over a frame-weight grid in $[0, 1]$ (with Gaussian integrals over $\mathbb{R}$ handled by symmetry, Sampford chord/tangent bounds on $[0, 6]$, and separate tail bounds beyond $6$),
  a kernel-checked 79-bin certificate at $\mu = 394 / 100000$, and orthogonal
  prism extrusion to prove $C_{70a} \ge 120281 / 100000 = 1.20281$.

Selected lower bounds on $C_{70a}$ (from the `70a` catalog, December 2026; `*` marks
limited independent verification; this formalization is likewise unreviewed):

| Reference | Lower bound | Margin vs. reference |
| :--- | :--- | :--- |
| Brunn–Minkowski (trivial) | $1$ | $+0.20281$ |
| V. Patankar (2026, `[Pat2026]`) | $1.201927$ | $+8.83 \times 10^{-4}$ |
| Ricardo Pinho (2026, `[Pin2026]`) | $1.20194336$ | $+8.6664 \times 10^{-4}$ |
| Reid Ryo Kawane (2026, `[Kaw2026-70a]`) | $1.2028^*$ | $+1.0 \times 10^{-5}$ |
| **This formalization (Lean 4.36.0, unreviewed)** | **$120281 / 100000 = 1.20281$** | — |

## Proof Architecture

1. **Entry Points**:
   - `Challenge.lean` — Standalone target definitions (`IsSymmConvexBody`, `AdmissibleRBM`)
     and statement of `ReverseBrunnMinkowskiLB.reverse_brunn_minkowski_ge` (contains the
     single intentional Comparator `sorry` placeholder; not imported by `Solution.lean`).
   - `Solution.lean` — Proves `ReverseBrunnMinkowskiLB.reverse_brunn_minkowski_ge` from
     `ReverseBrunnMinkowskiLB.DisjointPrismBridge`.
   - `AxiomAudit.lean` — Prints the axioms of `ReverseBrunnMinkowskiLB.reverse_brunn_minkowski_ge`.
2. **Quantitative Reverse Brascamp-Lieb and Mehler Stability**:
   - `ScalarC2pt.lean`, `Truncation.lean` — Weighted log-sum-exp variance bound `c2pt` and
     clamping monotonicity `phiDet_clamp_le` for positive-definite frame matrices.
   - `GaussianMehler.lean`, `MehlerEvenBound.lean`, `GaussMehlerJoint.lean` — Exact Gaussian
     moments and Hermite-Mehler correlation lower bounds for Parseval frames.
   - `BallBarthe.lean`, `BartheIntegral.lean`, `GaugeLaplace.lean`, `BartheVolumeBound.lean` —
     Pushforward transport map `tMap`, Jacobian determinant identity, Laplace-gauge volume
     formula, and `projCrossPolytope_volume_lb`.
3. **Continuous B4 Enclosure and Two-Tier Component Transfer Certificate**:
   - `SampfordConcavity.lean`, `ContinuousCertBridge.lean` — Concavity of the log inverse
     Mills ratio, chord/tangent enclosures, and exact Gaussian interval moments.
   - `B4GridData.lean`, `B4GridBins0..7.lean`, `B4GridPairs0..3.lean`, `B4GridCert.lean`,
     `B4ExpQuadSound.lean`, `B4IntegralSound.lean` — Kernel-verified integer grid
     certificates over the frame-weight parameter in $[0, 1]$. For the Gaussian
     moment integrals over $\mathbb{R}$, Lean uses symmetry, applies Sampford
     chord and tangent bounds on grid segments in $[0, 6]$, and bounds the
     Gaussian tail on $(6, \infty)$ separately (`exp_neg_half_sq_tail_at_6`,
     `b4EvalBin_sound`), deriving the four lower-bound coefficients
     $K = (0.06050, 0.02010, 0.05750, 0.01850)$ (`b4_two_tier_pair_lb`) under the
     respective weight and correlation conditions ($\rho^2 > 3/4$ for the
     $(1 - \rho^2)$ coefficients and $\rho^2 \le 3/4$ for the $\rho^2$ coefficients).
   - `TransferCert.lean`, `TransferCertM2Defs.lean`, `TransferCertM2ChecksA/B.lean`,
     `TransferCertEndpointDefs.lean`, `TransferCertEndpointChecksA/B.lean`,
     `TransferCertSound.lean`, `TransferCertFull.lean`, `ComponentSoundness.lean`,
     `ComponentTheorem.lean`, `FrameEntropyBridge.lean` — 79-bin two-tier component
     transfer cancellation at $\mu = 394 / 100000$ and frame-entropy deficit bridge.
4. **Szász Inequality, Orthogonal Prism Extrusion, and Asymptotic Closure**:
   - `Szasz.lean`, `SzaszFull.lean`, `SzaszAMGM.lean` — Schur-complement and block-Sylvester
     proof of Szász's inequality and the unimodular Gram-minor AM–GM lower bound.
   - `ZonotopeReduction.lean`, `DisjointPrismGeom.lean`, `DisjointPrism.lean`,
     `RBMAsymptotics.lean`, `DisjointPrismBridge.lean` — Exact volume
     $|B_1^n| = 2^n / n!$, fixed-cardinality orthogonal prism extrusion
     `addSegs_volume_ge_gram_sum`, active-column Parseval reduction
     `ortho_proj_crossPolytope_volume_lb`, and asymptotic limit closure
     `reverse_brunn_minkowski_ge_main`.

## Scope and Limitations

- `Solution.lean` proves `∀ C, AdmissibleRBM C → (120281 : ℝ) / 100000 ≤ C`. Passing to
  `sInf {C | AdmissibleRBM C}` requires Milman's finiteness theorem (`{C | AdmissibleRBM C}`
  nonempty), which is not formalized in this repository.
- `Solution.lean` and all modules in its import closure contain zero `sorry` and zero
  `native_decide`; `Challenge.lean` contains the single intentional Comparator `sorry`
  placeholder. `comparator.json` and `AxiomAudit.lean` provide Comparator configuration
  and axiom-inspection entry points.
- Offline scripts that generated the integer grid and bin tables are not included; Lean
  verifies the supplied tables directly in the kernel.

## Building

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`lake build` compiles `Solution` and `Challenge` (emitting a warning for the intentional
`sorry` placeholder in `Challenge.lean`).

## References

Citations and identifiers are listed in [`formalization.yaml`](formalization.yaml).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
