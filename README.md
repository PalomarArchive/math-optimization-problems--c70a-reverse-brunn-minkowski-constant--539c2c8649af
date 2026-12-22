# Reverse Brunn–Minkowski Constant (`C_70a`): Lean Lower Bound (`>= 120281/100000`) and Analytic Upper Bound (`<= 20722/10000`)

This repository contains two separate deliverables for [`teorth/optimizationproblems` constant `70a`](https://teorth.github.io/optimizationproblems/constants/70a.html) (the symmetric Reverse Brunn–Minkowski constant, `constants/70a.md`):

- **Lower bound — Lean 4.36.0 (`lower-bound-lean/`)**: proves `ReverseBrunnMinkowskiLB.reverse_brunn_minkowski_ge`, establishing $C_{70a} \ge 120281/100000 = 1.20281$ given Milman's finiteness theorem (zero `sorry` in `Solution.lean` closure, standard axioms only; see [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).
- **Upper bound — analytic proof + numerical certificate (root `PROOF.md`, `certificate/`, `verify/`)**: unrefereed analytic proof with a standalone Python-stdlib 110-digit directed-interval certificate for $C_{70a} \le 20722/10000 = 2.0722$ (not formalized in Lean).

---

## Analytic Upper-Bound Package (`PROOF.md`, `certificate/`, `verify/`)

This package provides a self-contained analytic proof (`PROOF.md`), an exact
rational certificate (`certificate/certificate_c20b.json`), and a standalone
zero-dependency Python-stdlib outward-rounded interval verifier
(`verify/verify_stdlib.py`) targeting **`teorth/optimizationproblems` constant
`70a`** (the symmetric Reverse Brunn--Minkowski constant, `constants/70a.md`),
certifying the explicit dimension-free upper bound

$$C_{70a} \le \frac{20722}{10000} = 2.0722, \qquad C_{\mathrm{RBM}}^{\mathrm{gen}} \le \frac{27033}{10000} = 2.7033,$$

derived via a non-symmetric Reverse Brunn--Minkowski bridge (`PROOF.md`, §5)
from the companion even and general log-concave slicing bounds

$$L_{\mathrm{sym}} \le \frac{2982}{10000} = 0.2982, \qquad L_{\mu,\mathrm{even}}^{\mathrm{peak}} \le \frac{8105}{10000} = 0.8105 < 1, \qquad C_{20b} \le \frac{3890}{10000} = 0.3890,$$

where, for a full-dimensional log-concave probability measure $\mu$ on
$\mathbb{R}^n$ ($n \ge 1$, $\Sigma_\mu \succ 0$; excluding 0-dimensional point
masses), $L_\mu := e^{-\mathrm{Ent}(\mu)/n}(\det\mathrm{Cov}(\mu))^{1/(2n)}$
(for a non-Dirac log-concave law whose support has affine hull $E = \mathrm{aff}(\mathrm{supp}(\mu)) \cong \mathbb{R}^k$, $1 \le k < n$, $\mu$ is full-dimensional in $E$ and $\mathrm{Ent}_E(\mu)$, $\mathcal{H}_E(\mu)$, $\Sigma_{\mu,E} \succ 0$, and $L_\mu$ are defined intrinsically on $E$ with $k$-dimensional Lebesgue measure, matching `teorth/optimizationproblems` `constants/20b.md`, and coincide with
$L_K = |K|^{-1/n}(\det\mathrm{Cov}(K))^{1/(2n)}$ for convex bodies
$K \subset \mathbb{R}^n$).

## Context, Positioning, and Prior Work

- **Primary target (`70a`, Reverse Brunn--Minkowski constant):** Vitali D.
  Milman (*Inégalité de Brunn-Minkowski inverse et applications à la théorie
  locale des espaces normés*, *C. R. Acad. Sci. Paris Sér. I Math.* **302**
  (1986), no. 1, 25--28; see also G. Pisier, *The Volume of Convex Bodies and
  Banach Space Geometry*, Cambridge Univ. Press, 1989) proved the qualitative
  dimension-free finiteness $C_{70} < \infty$ (the current entry recorded on
  `constants/70a.md`). Theorem 5.1
  (`PROOF.md`, §5) gives a self-contained candidate upper bound
  $C_{70a} \le 20722/10000 = 2.0722$ for centrally symmetric convex bodies,
  together with a non-symmetric bridge yielding
  $C_{\mathrm{RBM}}^{\mathrm{gen}} \le 27033/10000 = 2.7033$ self-contained
  from Theorem A (or $< 2.55691$ when paired with the general bound
  $C_{20b} \le 1/e$ of OpenAI (2026) (`[OAI2026]`) below; reported as an
  informational check by `verify/verify_stdlib.py`).
- **Companion even slicing bound (vs. cube conjecture and `[KM2026]` §5):** On
  `constants/20b.md`, the conjectured supremum for centrally symmetric convex
  bodies is the cube value $1/\sqrt{12} \approx 0.288675$ (and `[KM2026]`
  discusses the analogous conjecture for even log-concave measures). Note that
  the general entropy bound $C_{20b} \le 1/e \approx 0.36787944$ of `[OAI2026]`
  also applies to even measures, and `[KM2026]` (§5, p. 7) reports numerical
  even entropy-lower-bound estimates $c_e \approx 1.22251$ and $1.22825$
  (corresponding to $L_{\mathrm{sym}} \approx 0.29449$ and $0.29280$, smaller
  than $0.2982$, without full verification details in the preprint). Theorem B1
  supplies a self-contained reproducible certificate for
  $L_{\mathrm{sym}} \le 2982/10000 = 0.2982$ and
  $L_{\mu,\mathrm{even}}^{\mathrm{peak}} \le 8105/10000 < 1$. Because this is a
  strong unrefereed analytic claim (not formalized in a proof assistant),
  §§1--5 and Appendices A--B in `PROOF.md` await independent review.
- **OpenAI (2026) (`[OAI2026]`):** OpenAI, *A sharp entropy bound and the
  simplex inequality for isotropic constants*, 5 Oct 2026 preprint
  (`https://github.com/openai/math/tree/main/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026`),
  Theorem 1.2, establishes the sharp general entropy bound $c_a = 1$, implying
  $C_{20b} \le 1/e \approx 0.36787944$ (matching the simplex lower bound). That
  result strictly supersedes the independent finite-step general construction
  $C_{20b} \le 3890/10000 = 0.3890$ proved in Theorem A; **no record or
  optimality is claimed on general $C_{20b}$**.
- **Christian Kipp and Emanuel Milman (`[KM2026]`):** *A simple proof of the
  Slicing Theorem via Gaussian transport* (`arXiv:2611.41211v1`, 30 Nov 2026;
  `https://arxiv.org/abs/2611.41211`), who introduced the Gaussian-transport
  framework (optimal linear position $\mathbf{E}[\tau] = I_n$ and the
  second-derivative transport identity, followed in `PROOF.md` Lemmas 2.1--2.2)
  yielding $L_\mu^{\mathrm{peak}} < 1$ for even log-concave measures (§4.1) and
  $L_K < \sqrt{2}/e \approx 0.52026$ for convex bodies (§4.2). Building on
  `[KM2026]`, this package introduces square-root-free rational-pole plus
  shifted-log test functions, exact 2D $(q, x)$ collapse, certified 110-digit
  interval enclosures, and the explicit RBM bridge in §5.
- **Klartag and Lehec (`[KL2024]`):** B. Klartag and J. Lehec, *Affirmative
  resolution of Bourgain's slicing problem using Guan's bound*, *Geom. Funct.
  Anal.* **35** (2025), 1147--1168 (`arXiv:2412.15044`), who resolved
  Bourgain's slicing conjecture ($C_{20b} < \infty$).
- **Classical references:**
  - R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer (1997);
  - S. G. Bobkov and M. Madiman, *The entropy per coordinate of a random vector is highly constrained under convexity conditions*, *IEEE Trans. Inform. Theory* **57** (2011), no. 8, 4940--4954;
  - C. Borell, *Convex measures on locally convex spaces*, *Ark. Mat.* **12** (1974), 239--252;
  - Y. Brenier, *Polar factorization and monotone rearrangement of vector-valued functions*, *Comm. Pure Appl. Math.* **44** (1991), no. 4, 375--417;
  - L. A. Caffarelli, *The regularity of mappings with a convex potential*, *J. Amer. Math. Soc.* **5** (1992), no. 1, 99--104; and *Monotonicity properties of optimal transportation and the FKG and related inequalities*, *Comm. Math. Phys.* **214** (2000), no. 3, 547--563;
  - D. Cordero-Erausquin and A. Figalli, *Regularity of monotone transport maps between unbounded domains*, *Discrete Contin. Dyn. Syst.* **39** (2019), no. 12, 7101--7112;
  - NIST Digital Library of Mathematical Functions (DLMF), §5.11(iii), eq. (5.11.7) (`https://dlmf.nist.gov/5.11#iii`, real-argument Stirling remainder bound);
  - I. Z. Ruzsa, *On the cardinality of $A + A$ and $A - A$*, in *Combinatorics (Keszthely, 1976)*, Vol. II, Colloq. Math. Soc. János Bolyai **18**, North-Holland (1978), 933--938;
  - R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd ed., Cambridge Univ. Press (2014);
  - C. E. Shannon, *A mathematical theory of communication*, *Bell Syst. Tech. J.* **27** (1948), 379--423 and 623--656.

## Verification Scope (`*` Certificate Status)

This deliverable is a **human-readable analytic proof paired with an
outward-rounded rational interval certificate** (corresponding to the `*`
notation in `teorth/optimizationproblems`), not a kernel-checked Lean 4
formalization:

- **Numerical certificate checked by `verify/verify_stdlib.py`:** zero
  third-party dependencies; uses strictly directed 110-digit Python `decimal`
  four-operation arithmetic (`ROUND_FLOOR` / `ROUND_CEILING` only, with a
  built-in startup self-test for `exp(2^-268)` and full-precision identity
  checks). All elementary functions are certified explicitly without trusting
  library transcendental rounding: `sqrt` and `cbrt` via exact directed
  squaring/cubing, `exp` via binary reduction to $[0, 1/8]$ plus nonnegative
  Taylor sum with Lagrange remainder, `ln` via power-of-2 reduction plus
  nonnegative `atanh` series with geometric remainder, and $\pi$ via Machin's
  alternating series. Every verification check raises `ValueError` at runtime
  (enforced identically under `python3 -B -O`). Verifies strict JSON parsing
  (rejecting raw floats, duplicate keys, and non-finite constants), exact
  branch constants $(p_{\mathrm{P}}, d_{\mathrm{H}}) = (1, 2)$ (general) and
  $(2, 3)$ (even), structural positivity guards ($h_{\mathrm{floor}} > 0$), all
  analytic 2D/1D asymptotic tail checks, compact 2D core positivity
  ($\Delta(q, x) > 0$, 14,578 even + 18,872 general monotone boxes), compact 1D
  core lower bounds ($\psi(r) > c_0$, 131 even + 117 general MVT boxes), the
  bridge hypothesis $0 < p < 1$, and exact `Fraction` outward-rounded enclosures
  of all computed bound expressions (never claiming two-sided bounds on the
  mathematical constants).
- **Analytic reductions (human prose in `PROOF.md`):** optimal linear position
  and Brenier--Caffarelli transport identities (§2), logarithmic-mean bounds and
  2D/1D variational reductions (§3--§4), Reverse Brunn--Minkowski bridge (§5),
  cutoff justification (Appendix A), and regularization of arbitrary log-concave
  densities (Appendix B).

## Contents

| Path | Description |
| :--- | :--- |
| `lower-bound-lean/` | Lean 4.36.0 lower-bound formalization (`C_70a >= 120281/100000`; own `SHA256SUMS.txt`) |
| `PROOF.md` | Analytic upper-bound proof (§1--§6, Appendices A--B; not Lean-verified) |
| `certificate/certificate_c20b.json` | Exact rational witness (zero raw JSON floats) |
| `verify/verify_stdlib.py` | Standalone zero-dependency 110-digit stdlib directed `Decimal` verifier |
| `SHA256SUMS.txt` | SHA-256 manifest for all tracked repository files except itself |
| `LICENSE` | CC-BY-NC-SA-4.0 license |

## Reproduction

Requires only Python 3.10+ (standard library, zero third-party packages):

```bash
python3 verify/verify_stdlib.py
```

Also verified identically under optimized bytecode (`python3 -B -I -O verify/verify_stdlib.py`).
Expected status: `ALL NUMERICAL CERTIFICATE CHECKS PASSED (EXIT 0)` (typically 15--45 seconds depending on hardware). Printed intervals enclose the computed upper-bound (or
entropy lower-bound) expressions; the universal constant bounds rely on the
analytic reductions in `PROOF.md`.

## Scope & Workflow

Offline numerical optimization produced the rational witness and bridge
parameters in `certificate/certificate_c20b.json`; all 2D/1D numerical
inequalities, tail bounds, and rational threshold comparisons are mechanically
verified by `verify/verify_stdlib.py`. The analytic reductions in `PROOF.md`
(§§1--5 and Appendices A--B) are unrefereed exposition (no independent
third-party referee report or Lean 4 formalization accompanies this package).

## AI Assistance

Prepared with AI assistance.

## License

Released under CC-BY-NC-SA-4.0; see `LICENSE`.
