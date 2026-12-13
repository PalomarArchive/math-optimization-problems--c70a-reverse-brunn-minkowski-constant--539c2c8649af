# Reverse Brunn–Minkowski Constant ($C_{70} \le 2.0722$) and Even Slicing ($L_{\mathrm{sym}} \le 0.2982$)

**Target:** `teorth/optimizationproblems` (`constants/70a.md`; companion slicing bounds relate to `constants/20b.md`).

## Prior Work, Positioning, and Verification Scope

This note proves $C_{70} \le 20722/10000$ (symmetric RBM) and $C_{\mathrm{RBM}}^{\mathrm{gen}} \le 27033/10000$, via even slicing $L_{\mathrm{sym}} \le 2982/10000$ (~3.3% above the cube $1/\sqrt{12}$), $L_{\mu,\mathrm{even}}^{\mathrm{peak}} \le 8105/10000 < 1$, and an independent general bound $C_{20b} \le 3890/10000$:
- **V. D. Milman** (1986; Pisier 1989): $C_{70} < \infty$ (`constants/70a.md`; explicit in §5);
- **OpenAI** (5 Oct 2026, Thm. 1.2): $c_a = 1 \implies C_{20b} \le 1/e \approx 0.3679$, superseding Thm. A on general $C_{20b}$ (no superiority claimed; with Thm. 5.1, $C_{\mathrm{RBM}}^{\mathrm{gen}} < 2.55691$);
- **Klartag–Lehec** (2025, `[KL2024]`, $C_{20b}<\infty$); **Kipp–Milman** (`arXiv:2611.41211v1`, `[KM2026]`, §4.1 $L_\mu^{\mathrm{peak}}<1$, §4.2 $L_K<\sqrt{2}/e$; Lemmas 2.1–2.2 follow `[KM2026]`, §§3–5 add rational-pole/shifted-log tests, 2D $(q,x)$ collapse, and the explicit RBM bridge).

**Verification boundary (`*`):** Prepared with AI assistance. §§1–5 and App. A–B are unrefereed prose (no Lean 4 or referee check). Numerical checks are certified from `certificate/certificate_c20b.json` by `verify/verify_stdlib.py` (110-digit directed `Decimal`; $(p_{\mathrm{P}}, d_{\mathrm{H}}) = (1, 2)$ general, $(2, 3)$ even).

---

## 1. Definitions and Main Theorems

For an absolutely continuous, **full-dimensional** log-concave probability measure $\mu = f(x)\,dx$ on $\mathbb{R}^n$ ($n \ge 1$, covariance $\Sigma_\mu := \mathrm{Cov}(\mu) \succ 0$), matching `constants/20b.md`, define
$$\mathrm{Ent}(\mu) := -\int_{\mathbb{R}^n} f\log f\,dx, \qquad \mathcal{H}(\mu) := \mathrm{Ent}(\mu) - \frac{1}{2}\log\det\Sigma_\mu, \qquad L_\mu := e^{-\mathcal{H}(\mu)/n} = e^{-\mathrm{Ent}(\mu)/n}(\det\Sigma_\mu)^{1/(2n)}.$$
Both $\mathcal{H}(\mu)$ and $L_\mu$ are invariant under invertible affine maps. For any convex body $K \subset \mathbb{R}^n$ (nonempty interior) with uniform law $\lambda_K$, $\mathrm{Ent}(\lambda_K) = \log|K|$, so $L_{\lambda_K} = |K|^{-1/n}(\det\mathrm{Cov}(K))^{1/(2n)} = L_K \le C_{20b} := \sup_{n \ge 1}\sup_{\mu\text{ non-Dirac log-concave}} L_\mu$.

*Intrinsic-dimension extension:* Point masses ($k = 0$) are excluded because $\mathrm{Ent}$ and $\det\Sigma_\mu$ require positive dimension. For any non-Dirac log-concave $\mu$ on $\mathbb{R}^n$ with proper affine hull $E := \mathrm{aff}(\mathrm{supp}(\mu)) \cong \mathbb{R}^k$ ($1 \le k < n$), $\mu$ is full-dimensional in $E$ ($\Sigma_{\mu,E} \succ 0$), and $\mathrm{Ent}_E(\mu)$, $\mathcal{H}_E(\mu)$, $\|f_E\|_\infty$, $L_\mu := e^{-\mathcal{H}_E(\mu)/k}$, $L_\mu^{\mathrm{peak}} := \|f_E\|_\infty^{1/k}(\det\Sigma_{\mu,E})^{1/(2k)}$ are defined intrinsically on $E$; every dimension-free bound below applies identically.

- **Theorem A ($C_{20b}$).** *For all $n \ge 1$ and full-dimensional (hence all non-Dirac, via intrinsic $k \ge 1$) log-concave $\mu$, $\frac{1}{n}\mathcal{H}(\mu) > 0.9443$ and $L_\mu \le 0.388935 < 3890/10000$.*
- **Theorem B1 (Even Slicing and Peak Bound).** *For all $n \ge 1$ and full-dimensional (hence all non-Dirac) even log-concave $\mu$, $\frac{1}{n}\mathcal{H}(\mu) > 1.2102$, $L_\mu \le 0.298138 < 2982/10000$, and $L_\mu^{\mathrm{peak}} := \|f\|_\infty^{1/n}(\det\Sigma_\mu)^{1/(2n)} \le e L_\mu < 8105/10000 < 1$.*
- **Theorem B2 and Corollary C (Reverse Brunn–Minkowski).** *For all $n \ge 1$ and convex bodies $B_1, B_2 \subset \mathbb{R}^n$, there exists $u \in \mathrm{GL}_n(\mathbb{R})$ with $|\det u|=1$ such that $|u(B_1)+B_2|^{1/n} \le C(|B_1|^{1/n}+|B_2|^{1/n})$, with $C = C_{70} < 20722/10000$ (symmetric) and $C = C_{\mathrm{RBM}}^{\mathrm{gen}} < 27033/10000$ (general).*

---

## 2. Gaussian Transport Setup for Centered Regular Log-Concave Laws

In Sections 2–4, assume $\mu = e^{-V(x)}\,dx$ is **centered** ($\int x\,d\mu = 0$) and smooth strictly log-concave:
$$V \in C^\infty(\mathbb{R}^n), \qquad \alpha I_n \preceq \nabla_x^2 V(x) \preceq \beta I_n \quad (\forall x \in \mathbb{R}^n), \tag{2.1}$$
for constants $0 < \alpha \le \beta < \infty$ (general log-concave densities follow by Appendix B). Let $\gamma$ be the standard Gaussian on $\mathbb{R}^n$ with density $\rho(z) = (2\pi)^{-n/2}e^{-|z|^2/2}$, and $\mathbf{E}[\cdot]$ expectation under $\gamma$. By Brenier (1991) and Caffarelli (1992, 2000) / Cordero-Erausquin–Figalli (2019), the unique optimal transport map $T = \nabla_z\varphi$ ($\varphi$ convex) pushing $\gamma$ to $\mu$ is a $C^\infty$ diffeomorphism with Jacobian $\tau(z) := dT(z) = \nabla_z^2\varphi(z)$ satisfying
$$m I_n \preceq \tau(z) \preceq M I_n, \qquad m := \beta^{-1/2} > 0, \quad M := \alpha^{-1/2} < \infty. \tag{2.2}$$
Note $\mathbf{E}[T(Z)] = 0$; when $\mu$ is even, uniqueness gives $T(-z) = -T(z)$ and $\tau(-z) = \tau(z)$.

**Lemma 2.1 (Optimal Linear Position $\mathbf{E}[\tau] = I_n$, following `[KM2026]`).** *For any centered $\mu$ satisfying (2.1), there exists $A \succ 0$ such that $A_\#\mu$ remains centered, satisfies (2.1) (with updated constants), preserves evenness, and has Brenier map $T_A$ from $\gamma$ satisfying $\mathbf{E}[\tau_A] = I_n$.*

*Proof.* Let $\mathcal{C} := \{\mathbf{E}[X \otimes Z] : X \sim \mu, Z \sim \gamma\text{ coupled}\}$. Couplings are weakly compact, and Cauchy–Schwarz bounds $\mathbf{E}[|X||Z|\mathbf{1}_{\{|X|\vee|Z|>R\}}] \le (\mathbf{E}[|X|^2\mathbf{1}_{\{|X|>R\}}]\mathbf{E}|Z|^2)^{1/2} + (\mathbf{E}|X|^2\mathbf{E}[|Z|^2\mathbf{1}_{\{|Z|>R\}}])^{1/2} \to 0$ uniformly as $R\to\infty$, so $\mathcal{C}$ is compact and convex. The initial Brenier map gives $\mathbf{E}[\tau_0] \succeq m I_n \succ 0$, so $\max_{M \in \mathcal{C}}\det M > 0$. Since $\mathcal{C} O = \mathcal{C}$ for $O \in O(n)$, polar decomposition yields a symmetric positive-definite maximizer $M_* \in \mathcal{C}$. Differentiating $\log\det(M_* + s(M - M_*))$ at $s = 0^+$ gives $\mathrm{Tr}(M_*^{-1} M) \le n$ on $\mathcal{C}$. Set $A := M_*^{-1} \succ 0$; linearity preserves centering, (2.1) ($\nabla^2 V_A = A^{-1}(\nabla^2 V \circ A^{-1})A^{-1}$), and evenness. A coupling realizing $M_*$ maximizes $\mathbf{E}\langle AX, Z\rangle = \mathrm{Tr}(AM)$ and minimizes $\mathbf{E}|AX - Z|^2$, so Brenier uniqueness identifies $AX = T_A(Z)$ and Gaussian IBP gives $\mathbf{E}[\tau_A] = \mathbf{E}[T_A(Z)\otimes Z] = A M_* = I_n$. $\square$

Since $A_\#\mu$ leaves $\mathcal{H}(\mu)$ invariant, we assume henceforth $\mathbf{E}[T(Z)] = 0$ and $\mathbf{E}[\tau] = I_n$.

**Lemma 2.2 (Second-Derivative Transport Identity, following `[KM2026]`).** *Let $L u := -\rho^{-1}\mathrm{div}_z(\rho\tau^{-1}\nabla_z u)$ act entrywise. Then $\mathbf{E}[(Lu)v] = \mathbf{E}\langle\tau^{-1}\nabla_z u, \nabla_z v\rangle$ for $v \in C_c^\infty(\mathbb{R}^n)$, and pointwise on $\mathbb{R}^n$,*
$$I_n - L\tau = P + Q, \qquad P := \tau((\nabla_x^2 V)\circ T)\tau \succeq 0, \qquad Q_{ij} := \mathrm{Tr}\bigl(\tau^{-1}(\partial_{z_i}\tau)\tau^{-1}(\partial_{z_j}\tau)\bigr) \succeq 0. \tag{2.3}$$

*Proof.* Differentiating Monge–Ampère $V(T(z)) = \frac{|z|^2}{2} + \frac{n}{2}\log(2\pi) + \log\det\tau(z)$ once gives $\tau((\nabla_x V)\circ T) = z + \nabla_z\log\det\tau$. By full symmetry of third derivatives $\partial_{z_a}\tau_{cd} = \partial_{z_d}\tau_{ac}$, $\sum_a \partial_{z_a}(\tau^{-1})_{ab} = -\sum_{a,c,d}(\tau^{-1})_{ac}(\partial_{z_d}\tau_{ac})(\tau^{-1})_{db} = -(\tau^{-1}\nabla_z\log\det\tau)_b$, so $Lu = -\mathrm{Tr}(\tau^{-1}\nabla_z^2 u) + \langle(\nabla_x V)\circ T, \nabla_z u\rangle$. Differentiating $V(T(z))$ a second time gives $\partial_{z_i}\partial_{z_j}(V\circ T) = P_{ij} + \langle(\nabla_x V)\circ T, \nabla_z\tau_{ij}\rangle$ and $\partial_{z_i}\partial_{z_j}\log\det\tau = \mathrm{Tr}(\tau^{-1}\nabla_z^2\tau_{ij}) - Q_{ij}$; subtracting gives (2.3). Convexity gives $P \succeq 0$, and $Q$ is the Hilbert–Schmidt Gram matrix of $\tau^{-1/2}(\partial_{z_i}\tau)\tau^{-1/2}$, so $Q \succeq 0$. $\square$

---

## 3. Logarithmic-Mean Bounds and Exact 2D $(q, x)$ Collapse

At each $z$, diagonalize $\tau(z) = \mathrm{diag}(\lambda_1,\dots,\lambda_n)$ ($\lambda_i \in [m, M]$) and set $C_{ijk} := \partial_{z_i}\tau_{jk}$ (totally symmetric). For smooth $g : (0,\infty) \to \mathbb{R}$, define the divided difference continuously on $(0,\infty)^2$ by $g[a,b] := (g(a)-g(b))/(a-b)$ for $a \ne b$ and $g[a,a] := g'(a)$. Then $(\partial_{z_k} g(\tau))_{ij} = g[\lambda_i,\lambda_j] C_{kij}$ for all $i,j$ including coincident eigenvalues $\lambda_i = \lambda_j$ (Bhatia 1997, Thm. V.3.3; elementary for $(\tau+\nu I)^{-1}$ and $\log(\tau+\lambda I) = \int_0^\infty \bigl((1+s)^{-1}I - (\tau+\lambda I+sI)^{-1}\bigr)\,ds$).

**Lemma 3.1 (Two-Sided Logarithmic-Mean Bounds).** *For $u, v > 0$, put $x := (uv)^{-1/2}$, $q := \frac{2\sqrt{uv}}{u+v} \in (0,1]$, and define the logarithmic divided difference $\ell[u^2,v^2] := \frac{\log(u^2)-\log(v^2)}{u^2-v^2}$ for $u \ne v$ and $\ell[u^2,u^2] := u^{-2}$ (the derivative of $\log r$ at $r = u^2$). Then*
$$\frac{3 q^2}{1 + 2 q}\,x^2 \;\le\; \ell[u^2, v^2] \;\le\; q^{4/3}\,x^2, \tag{3.1}$$
*with equality in both bounds when $u = v$ (i.e., $q = 1$).*

*Proof.* Define the logarithmic mean $L(u,v) := (u-v)/(\log u - \log v)$ for $u \ne v$ and $L(u,u) := u$; then $\ell[u^2,v^2] = \frac{2}{(u+v)L(u,v)}$ for all $u,v > 0$. At $u = v$ ($q = 1$), both bounds and $\ell[u^2,u^2]$ equal $u^{-2} = x^2$. For $u > v > 0$, put $t := \sqrt{u/v} > 1$.
1. For $\phi_L(t) := \log t - \frac{3(t^2-1)}{t^2+4t+1}$, $\phi_L'(t) = \frac{(t-1)^4}{t(t^2+4t+1)^2} \ge 0$ and $\phi_L(1)=0$, giving $L(u,v) \le \frac{u+4\sqrt{uv}+v}{6} = \frac{1+2q}{3qx}$, hence the lower bound.
2. With $s := \log t \ge 0$, $F(s) := \log\frac{\sinh s}{s} - \frac{1}{3}\log\cosh s$ satisfies $F'(s) = \frac{s(\cosh(2s)+2) - \frac{3}{2}\sinh(2s)}{3 s \sinh s\cosh s}$; with $y=2s$, the numerator equals $\frac{1}{2}\sum_{k=2}^\infty \frac{2k-2}{(2k+1)!}y^{2k+1} > 0$, giving $L(u,v) \ge (uv)^{1/3}(\frac{u+v}{2})^{1/3} = q^{-1/3}x^{-1}$, hence the upper bound. $\square$

**Lemma 3.2 (Rational+Log Test Functions and 2D $(q,x)$ Collapse).** *Choose $a_0 > w_1 > 0$, $a_1 \ge 0$, $a_2 > 0$, $a_p \ge 0$, $\nu > 0$, $0 \le C \le 1$, $\lambda > 0$, $D \ge 0$, $\mu > 0$, $b_1 > 0$, $u_v \ge 0$ with $b_1 > C/\lambda + D/\mu^2$ and $3 a_2 > u_v + w_1 b_1^2$. Define*
$$f(r) := a_0 + a_1 r + a_2 r^2 + a_p \frac{r}{r+\nu} > 0, \qquad h(r) := \log r - C\log(r+\lambda) + \frac{D}{r+\mu} + b_1 r.$$
*On $(q, x) \in (0, 1] \times (0, \infty)$, let $R(q) := (2-q^2)/q^2$, $K_\theta(q,x) := x^{-4} + 2\theta R(q) x^{-2} + \theta^2$, $U_\lambda := \sqrt{K_\lambda}$, $Q_\lambda := 2\sqrt{U_\lambda}/\sqrt{2 R(q) x^{-2} + 2\lambda + 2 U_\lambda}$,*
$$\Phi_{\mathrm{lb}}(q, x) := a_0 x^4 + 2 a_1 x^2 + 3 a_2 R(q)^{2/3} + a_p \frac{2 x^2\sqrt{K_\nu} - 1}{K_\nu}, \quad h_{\mathrm{hi}}(q,x) := q^{4/3} x^2 - C\frac{3 Q_\lambda^2}{(1+2Q_\lambda)U_\lambda} - \frac{D}{K_\mu} + b_1.$$
*If $\Delta(q,x) := \Phi_{\mathrm{lb}}(q,x) - u_v - w_1 h_{\mathrm{hi}}(q,x)^2 \ge 0$ on $(0,1]\times(0,\infty)$, then $\phi(a;b,c) := \frac{f(a)}{bc} + \frac{f[b,c]}{a} \ge u_v + w_1 h[b,c]^2$ for all $a,b,c > 0$, and*
$$p_{\mathrm{P}} u_v v + p_{\mathrm{P}} w_1 V_h \;\le\; \mathbf{E}\mathrm{Tr} f(\tau), \tag{3.2}$$
*where $v := \mathbf{E}\|\tau - I_n\|_{\mathrm{HS}}^2$, $V_h := \mathbf{E}\|h(\tau) - \mathbf{E}h(\tau)\|_{\mathrm{HS}}^2$, and $p_{\mathrm{P}}=1$ (general) or $p_{\mathrm{P}}=2$ (even).*

*Proof.* Testing (2.3) against $f(\tau) \succ 0$, dropping $P \succeq 0$, and integrating $\mathbf{E}\mathrm{Tr}(f(\tau)L\tau)$ by parts (Appendix A) yields $\mathbf{E}\mathrm{Tr} f(\tau) \ge \mathbf{E}\sum_{i,j,k}\phi(\lambda_k;\lambda_i,\lambda_j) C_{ijk}^2$. Writing $b=u^2, c=v^2$, $x=(uv)^{-1/2}$, $q=2\sqrt{uv}/(u+v)$ gives $bc=x^{-4}$, $b+c=2R(q)x^{-2}$, $(b+\theta)(c+\theta)=K_\theta(q,x)$.
1. *Eliminating $a > 0$:* $a_0/(bc)=a_0 x^4$; $a_1(a/(bc)+1/a) \ge 2a_1 x^2$ (AM-GM); $a_2(a^2/(bc) + (b+c)/a) \ge 3a_2 R(q)^{2/3}$ (3-term AM-GM); for the pole term with $t := a/\nu$ and $y := x^2\sqrt{K_\nu} > 1$, $\frac{a}{(a+\nu)bc}+\frac{\nu}{a K_\nu} - \frac{2y-1}{K_\nu} = \frac{(t(y-1)-1)^2}{K_\nu t(t+1)} \ge 0$. Thus $\phi(a;u^2,v^2) \ge \Phi_{\mathrm{lb}}(q,x)$.
2. *Bounding $h[u^2,v^2]$:* Since $0 < \ell[u^2+\lambda, v^2+\lambda] \le (\min(u^2,v^2)+\lambda)^{-1} < 1/\lambda$ (for $u=v$ as well as $u \ne v$) and $(u^2+\mu)(v^2+\mu) > \mu^2$, we have $h[u^2,v^2] > b_1 - C/\lambda - D/\mu^2 > 0$. Applying Lemma 3.1 to $\ell[u^2,v^2]$ (upper) and $\ell[u^2+\lambda, v^2+\lambda]$ (lower, with $U=\sqrt{u^2+\lambda}, V=\sqrt{v^2+\lambda}$) yields $0 < h[u^2,v^2] \le h_{\mathrm{hi}}(q,x)$, hence $h[u^2,v^2]^2 \le h_{\mathrm{hi}}(q,x)^2$.

Therefore $\mathbf{E}\mathrm{Tr} f(\tau) \ge u_v \mathbf{E}|\nabla_z\tau|^2 + w_1 \mathbf{E}|\nabla_z h(\tau)|^2$; entrywise Gaussian Poincaré ($\mathrm{Var}_\gamma g \le p_{\mathrm{P}}^{-1}\mathbf{E}|\nabla_z g|^2$, with $p_{\mathrm{P}}=2$ for even $g$) gives (3.2). $\square$

---

## 4. One-Dimensional Entropy Reduction (Theorems A and B1)

**Lemma 4.1 (Unified 1D Entropy Lower Bound).** *Under Lemma 3.2 (with $p_{\mathrm{P}}=1, d_{\mathrm{H}}=2$ general; $p_{\mathrm{P}}=2, d_{\mathrm{H}}=3$ even), let $\eta > 0$, $x_0 \ge 0$, $c_1 \in \mathbb{R}$, $\alpha := (4 p_{\mathrm{P}}\eta w_1)^{-1}$, $A := (2(d_{\mathrm{H}}+x_0))^{-1}$, $q_{\mathrm{coeff}} := p_{\mathrm{P}} u_v \alpha - A - \eta$, $d_2 := b_1 - \alpha a_2 + q_{\mathrm{coeff}}$, $d_1 := -b_1 - \alpha a_1 - 2 q_{\mathrm{coeff}} - c_1$, $d_0 := -\alpha a_0 + q_{\mathrm{coeff}} + c_1$, and*
$$\psi(r) := r\log r - C(r-1)\log(r+\lambda) + D\frac{r-1}{r+\mu} - \alpha a_p\frac{r}{r+\nu} + d_2 r^2 + d_1 r + d_0 \quad (r > 0). \tag{4.1}$$
*If $\psi(r) \ge c_0$ for all $r > 0$, then*
$$\frac{1}{n}\mathcal{H}(\mu) \;\ge\; c_* := \frac{1}{2}\log(2\pi e) - \frac{1}{2}\log\!\left(1 + \frac{x_0}{d_{\mathrm{H}}}\right) + A x_0 + c_0, \qquad L_\mu \;\le\; e^{-c_*}. \tag{4.2}$$

*Proof.* Integrating Monge–Ampère gives $\frac{1}{n}\mathcal{H}(\mu) = \frac{1}{2}\log(2\pi e) + \frac{1}{n}\mathbf{E}\mathrm{Tr}\log\tau - \frac{1}{2n}\log\det\Sigma_\mu$. Put $S(z) := T(z) - z$; then $\mathbf{E}[S(Z)] = 0$ and $\mathbf{E}[S(Z)\otimes Z] = \mathbf{E}[\tau - I_n] = 0$, so every coordinate of $S$ is supported on Hermite degrees $\ge d_{\mathrm{H}}$ ($2$ general, $3$ if $S$ is odd). Parseval gives $\mathbf{E}|S|^2 \le v/d_{\mathrm{H}}$ and $\mathrm{Tr}\Sigma_\mu = n + \mathbf{E}|S|^2 \le n + v/d_{\mathrm{H}}$, whence AM-GM and tangent convexity at $x_0$ yield $-\frac{1}{2n}\log\det\Sigma_\mu \ge -\frac{1}{2}\log(1 + x_0/d_{\mathrm{H}}) + A x_0 - A v/n$.

Since $\mathbf{E}[\tau - I_n] = 0$, Cauchy–Schwarz and AM-GM give $\mathbf{E}\mathrm{Tr}[(\tau-I_n)h(\tau)] - \eta v - \frac{1}{4\eta} V_h \le 0$. Adding $\alpha$ times (3.2) cancels $V_h$ identically, and subtracting $c_1\mathbf{E}\mathrm{Tr}(\tau-I_n) = 0$ yields
$$\frac{1}{n}\mathbf{E}\mathrm{Tr}\log\tau - A\frac{v}{n} \;\ge\; \frac{1}{n}\mathbf{E}\mathrm{Tr}\bigl[\log\tau + (\tau-I_n)h(\tau) - \alpha f(\tau) + q_{\mathrm{coeff}}(\tau-I_n)^2 - c_1(\tau-I_n)\bigr].$$
Using $\log r + (r-1)\log r = r\log r$ (exact $\gamma=1$ cancellation at $r \to 0^+$), each eigenvalue $r > 0$ contributes $\psi(r) \ge c_0$, proving (4.2). Appendix B extends (4.2) to arbitrary log-concave laws, proving Theorems A and B1.

*Peak-defined even corollary (Bobkov–Madiman 2011):* For even log-concave $f = \|f\|_\infty e^{-W}$ ($W : \mathbb{R}^n \to [0,\infty]$ convex, $W(0)=0$), $s W(x/s) \le W(x)$ for $s \ge 1$ gives $\int e^{-sW} \ge s^{-n}\int e^{-W}$; differentiating at $s = 1^+$ gives $\int W f\,dx \le n$, i.e., $\log\|f\|_\infty + \mathrm{Ent}(\mu) \le n$, so $L_\mu^{\mathrm{peak}} \le e L_\mu < 0.8105 < 1$. $\square$

---

## 5. Non-Symmetric Reverse Brunn–Minkowski Bridge (Theorem B2 and Corollary C)

V. D. Milman (1986; Pisier 1989) proved qualitative finiteness of the reverse Brunn–Minkowski constant; the bridge below converts an explicit $L_K$ bound into explicit universal $C_{70}$ and $C_{\mathrm{RBM}}^{\mathrm{gen}}$.

**Theorem 5.1.** *Given $0 < t_1 < t_2 \le 1$, $\alpha_1 > 0$, $0 < \beta_1 < 1$, set $m_1 := (1+\alpha_1^{-1})(1+t_1/\beta_1)\sqrt{\alpha_1^2+\beta_1^2}$, $m_2 := 2\sqrt{1+t_2^2}$, and assume $p := \frac{\log(m_2/m_1)}{\log(t_2/t_1)} \in (0,1)$. Put $\kappa_* := \max(\frac{m_1}{1+t_1}, m_1 t_1^{-p} p^p (1-p)^{1-p}, \frac{m_2}{1+t_2})$. Then for all compact convex bodies $B_1, B_2 \subset \mathbb{R}^n$, there exists $u \in \mathrm{GL}_n(\mathbb{R})$ with $|\det u|=1$ such that*
$$|u(B_1)+B_2|^{1/n} \;\le\; \kappa_*\sqrt{2\pi e}\,\max(L_{B_1}, L_{B_2})\bigl(|B_1|^{1/n}+|B_2|^{1/n}\bigr).$$

*Proof.* Put $a:=|B_1|^{1/n} \ge b:=|B_2|^{1/n}$, $t:=b/a \in (0,1]$, whiten translated unit-volume copies to isotropic $K_1, K_2$ ($\mathrm{Cov}(K_i)=L_{B_i}^2 I_n$, $L:=\max(L_{B_1},L_{B_2})$), and bound $|K_1+t K_2|^{1/n}$.
1. *Large $t$ (layer-cake and equal-mass cone comparison):* For independent $X \sim \mathrm{Unif}(K_1)$, $Y \sim \mathrm{Unif}(t K_2)$, $\mathbf{E}|X+Y|^2 = n(L_{B_1}^2+t^2 L_{B_2}^2) \le n(1+t^2)L^2$, and the density $f$ of $X+Y$ on $\Omega=K_1+t K_2$ has $f^{1/n}$ concave by Brunn–Minkowski. Let $f^*(x)=g(|x|)^n$ be its symmetric decreasing ball rearrangement on $B(0,R)$ ($R:=(|\Omega|/\omega_n)^{1/n}$, $\omega_n:=|B_2^n|$). Level-set ball rearrangement yields $\mathbf{E}|X+Y|^2 \ge \int_{B(0,R)} |x|^2 f^*(x)\,dx$; Brunn–Minkowski on superlevel sets makes $u \mapsto |\{f \ge u^n\}|^{1/n}$ concave and decreasing, so its inverse $g:[0,R)\to[0,\infty)$ is concave and nonincreasing with $g(R^-)\ge 0$ (setting $g(R):=0$ keeps $g$ concave on $[0,R]$). Compare $f^*$ with the equal-mass linear cone $h(x):=c_0(1-|x|/R)_+^n$ on $B(0,R)$ ($\int h = 1 = \int f^*$). Concavity with $g(R)=0$ makes $r\mapsto g(r)/(1-r/R)$ nondecreasing on $[0,R)$, so $f^*/h$ is nondecreasing in $|x|$ and some $r_0\in[0,R]$ satisfies $(|x|^2-r_0^2)(f^*-h)\ge 0$ a.e. on $B(0,R)$; integrating gives $\int |x|^2 f^* \ge \int |x|^2 h = R^2\frac{\int_0^1 u^{n+1}(1-u)^n\,du}{\int_0^1 u^{n-1}(1-u)^n\,du} = R^2\frac{B(n+2,n+1)}{B(n,n+1)} = \frac{n}{2(2n+1)}R^2$. Dividing by $n$ yields $(1+t^2)L^2 \ge \frac{\omega_n^{-2/n}}{2(2n+1)}|\Omega|^{2/n}$. By the real-argument Stirling bound $\Gamma(x+1) > \sqrt{2\pi x}(x/e)^x$ for all $x>0$ (NIST DLMF 5.11.7) at $x=n/2$, $\Gamma(\frac{n}{2}+1) > \sqrt{\pi n}(\frac{n}{2e})^{n/2}$, and $\pi n > e \implies (\pi n)^{1/n} > 1+\frac{1}{n} > 1+\frac{1}{2n}$, $\Gamma(\frac{n}{2}+1)^{2/n} > \frac{2n+1}{4e}$, hence $2(2n+1)\omega_n^{2/n} = \frac{2(2n+1)\pi}{\Gamma(n/2+1)^{2/n}} < 8\pi e$ and $|\Omega|^{1/n} \le 2\sqrt{1+t^2}\sqrt{2\pi e}\,L$.
2. *Small $t$ (sign-flipped Ruzsa):* Let $f_{\alpha,\beta}$ be the density of $\alpha X_1 + \beta X_2$, maximized at $-z_0$. Then $V := (-\alpha K_1)\cap(z_0+\beta K_2)$ has $|V|=\alpha^n\beta^n\|f_{\alpha,\beta}\|_\infty > 0$. Continuous Ruzsa (by lattice discretization of Ruzsa 1978 with interior shift) on $A=K_1$, $C=-t K_2$, $V$ gives $|K_1+t K_2|\,|V| \le |K_1-V|\,|V+t K_2| \le (1+\alpha)^n (t+\beta)^n$ (without symmetry). Shannon's Gaussian entropy maximizer gives $\|f_{\alpha,\beta}\|_\infty^{-1/n} \le \sqrt{2\pi e(\alpha^2+\beta^2)}L$, so $|K_1+t K_2|^{1/n} \le (1+\alpha^{-1})(1+t/\beta)\sqrt{\alpha^2+\beta^2}\sqrt{2\pi e}\,L$.
3. *Hölder chord and endpoints:* By Minkowski mixed volumes ($|K_1+s K_2| = \sum_{k=0}^n \binom{n}{k} W_k s^k$, $W_k \ge 0$), Hölder interpolates $[t_1,t_2]$ via $|K_1+t K_2|^{1/n} \le m_1 (t/t_1)^p\sqrt{2\pi e}\,L$, and $t^p/(1+t) \le p^p(1-p)^{1-p}$. Dividing by $1+t$, $(1+t/\beta_1)/(1+t)$ is increasing on $(0,t_1]$ (since $\beta_1<1$) and $\sqrt{1+t^2}/(1+t)$ is decreasing on $[t_2,1]$, so the outer regimes are bounded by $m_1/(1+t_1)$ and $m_2/(1+t_2)$, yielding $\kappa_*$. $\square$

In $\kappa_*\sqrt{2\pi e}\,e^{-c_*}$ from Thm. 5.1 and (4.2), $\sqrt{2\pi e}$ cancels $\frac{1}{2}\log(2\pi e)$ in $c_*$, giving $C_{70} < 2.0722$ (Thm. B1) and $C_{\mathrm{RBM}}^{\mathrm{gen}} < 2.7033$ (Thm. A); with $C_{20b} \le 1/e$ (OpenAI, 5 Oct 2026), $\kappa_*\sqrt{2\pi e}/e < 2.55691$.

---

## 6. Interval Certification of Global Cores and Tails

From `certificate/certificate_c20b.json`, `verify/verify_stdlib.py` certifies (General and Even) in 110-digit directed `Decimal` arithmetic:
1. **2D $\Delta(q,x) > 0$ on $(0,1]\times(0,\infty)$:** $h_{\mathrm{floor}} > 0$; Tail 1 ($x \le x_{\min}$): $3 a_2 - u_v - w_1(x_{\min}^2+b_1)^2 > 0$; Tail 2 ($x \ge x_{\max}$): $a_0 - w_1 > 0$ and quadratic value/derivative $>0$ at $x_{\max}^2$; Tail 3 ($q \le q_{\mathrm{small}}, x \le x_{\max}$): monotone bound $> 0$; Core $[q_{\mathrm{small}}, 1]\times[x_{\min}, x_{\max}]$: adaptive monotone subdivision.
2. **1D $\psi(r) > c_0$ on $(0,\infty)$:** Left tail $(0, r_{\min}]$ ($r_{\min} < 1/e$, $r\log r \ge r_{\min}\log r_{\min}$); Core $[r_{\min}, r_{\max}]$ via MVT trisection; Right tail $[r_{\max}, \infty)$ via $r\log r - C(r-1)\log(r+\lambda) \ge C\log(r_{\max}+\lambda) - C\lambda$ and quadratic positivity at $r_{\max}$.

Run `python3 verify/verify_stdlib.py` to certify: $L_{\mathrm{sym}} \le 0.29813710 < 0.2982$, $L_{\mu,\mathrm{even}}^{\mathrm{peak}} \le 0.81042066 < 0.8105 < 1$, $C_{70} \le 2.07217147 < 2.0722$, $C_{20b} \le 0.38893468 < 0.3890$, $C_{\mathrm{RBM}}^{\mathrm{gen}} \le 2.70325080 < 2.7033$, and informational $\kappa_*\sqrt{2\pi e}/e \le 2.55690852 < 2.55691$ (enclosures of bound expressions).

---

## Appendix A: Cutoff Truncation Justification for (3.2)

Under (2.1)–(2.2), $0 < m I_n \preceq \tau \preceq M I_n$, so $|\nabla_z\tau|^2 \le M^2\mathrm{Tr} Q$ and $|\tau^{-1}\nabla_z\mathrm{Tr}\tau| \le \frac{\sqrt{n}M}{m}\sqrt{\mathrm{Tr} Q}$. Testing $\mathrm{Tr}(2.3)$ against radial cutoffs $\eta_R^2$ ($0\le\eta_R\le 1$, $|\nabla_z\eta_R|\le 2/R$) yields $\mathbf{E}[\eta_R^2\mathrm{Tr} Q] \le n + \frac{1}{2}\mathbf{E}[\eta_R^2\mathrm{Tr} Q] + \frac{2n M^2}{m^2}\mathbf{E}|\nabla_z\eta_R|^2$, so Fatou gives $\mathbf{E}[\mathrm{Tr} Q] < \infty$ and $\nabla_z\tau \in L^2(\gamma)$. On $[m, M]$, $f, f'$ are bounded ($0 < f \le f(M)$, $0 \le f' \le K_f$), so $|\nabla_z f(\tau)| \le K_f|\nabla_z\tau| \in L^2(\gamma)$; testing (2.3) against $\eta_R^2 f(\tau)$ yields boundary error $O(R^{-1}\|\nabla_z\tau\|_2) \to 0$, and DCT gives (3.2) ($h'$ bounded on $[m,M]$, so $h(\tau) \in H^1(\gamma)$). $\square$

## Appendix B: Regularization of Arbitrary Log-Concave Densities

For full-dimensional log-concave $f = e^{-V}$ on $\mathbb{R}^n$, convexity along rays yields $f(x) \le C e^{-c|x|}$ ($c, C > 0$; Borell 1974). For $\delta > 0$, let $\gamma_\delta = \mathcal{N}(0, \delta I_n)$, $\tilde{f}_\delta(x) := Z_\delta^{-1} e^{-\delta|x|^2/2}(f * \gamma_\delta)(x)$, $m_\delta := \int x \tilde{f}_\delta\,dx$, $f_\delta(x) := \tilde{f}_\delta(x + m_\delta)$. By Prékopa–Leindler and log-Laplace differentiation, $0 \preceq -\nabla^2\log(f*\gamma_\delta) \preceq \delta^{-1}I_n$, so $V_\delta := -\log f_\delta \in C^\infty(\mathbb{R}^n)$ satisfies $\delta I_n \preceq \nabla^2 V_\delta \preceq (\delta + \delta^{-1})I_n$, is centered, and stays even ($m_\delta = 0$) when $f$ is even. As $\delta \downarrow 0$, $f * \gamma_\delta \to f$ in $L^1$ and a.e., $Z_\delta \to 1$, and $\tilde{f}_\delta(x) \le C' e^{-c|x|}$ uniformly; with $|t\log t| \le C''\sqrt{t}$ on $[0, C']$, DCT gives $\Sigma_{\mu_\delta} \to \Sigma_\mu$ and $\mathrm{Ent}(\mu_\delta) \to \mathrm{Ent}(\mu)$, hence $\mathcal{H}(\mu) = \lim_{\delta\downarrow 0}\mathcal{H}(\mu_\delta) \ge c_* n$. $\square$

## References

Bhatia (1997, *Matrix Analysis*, Springer); Bobkov–Madiman (2011, *IEEE TIT* **57**:4940–4954); Borell (1974, *Ark. Mat.* **12**:239–252); Brenier (1991, *CPAM* **44**:375–417); Caffarelli (1992, *JAMS* **5**:99–104; 2000, *CMP* **214**:547–563); Cordero-Erausquin–Figalli (2019, *DCDS* **39**:7101–7112); Kipp–Milman (2026, `arXiv:2611.41211v1`); Klartag–Lehec (2025, *GAFA* **35**:1147–1168); V. D. Milman (1986, *C. R. Acad. Sci. Paris* **302**:25–28); OpenAI (5 Oct 2026 preprint, *A sharp entropy bound and the simplex inequality for isotropic constants*); Pisier (1989, CUP); NIST DLMF §5.11(iii) (eq. 5.11.7); Ruzsa (1978, *Colloq. Math. Soc. János Bolyai* **18**:933–938); Schneider (2014, CUP); Shannon (1948, *BSTJ* **27**:379–423).
