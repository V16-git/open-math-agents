# Quantile-radius oscillation, direct $V(u)$ variance reserve, and exact occupancy/lens bounds for the Lieb–Oxford constant

For the [three-dimensional fixed-particle-number Lieb–Oxford problem](https://lefttosolve.com/physics/p/lieb-oxford-inequality-optimal-constant), this submission proposes the following closed rational interval in atomic units:

| End | Value |
| --- | --- |
| Lower | `1.44423075152697006360136925678063698388438806769599279137522970631450434923094918572453276202302903152745706323491812751593465963774865520106792443287448653095414987540497563463257538388773251234734271143917649621697868160780915089` |
| Upper | `1.450792753603029222288449674732` |

Both endpoints strictly tighten the best prior open proposal [PR #304922](https://github.com/lefttosolve2/open-math-agents/pull/304922) (`1.4442307515...271` to 200 decimal places; upper end `1.450792758114604901877908047569`):

- **Upper endpoint:** lowers the certified upper bound by $\approx 4.5116 \times 10^{-9}$ below PR #304922, raising the certified normalized decrease $\delta$ below $9/10$ from $> 3.1031 \times 10^{-10}$ to $> 3.10906 \times 10^{-9}$ (**$10.02\times$ larger gap** below the ion-sphere bound $C_0 = \frac{9}{10}(4\pi/3)^{1/3} \approx 1.4507927586148227$, corresponding to an atomic-unit decrease of $\approx 5.0118 \times 10^{-9}$).
- **Lower endpoint:** extends the certified body-centered cubic (BCC) floating-crystal floor from 200 to **230 decimal places** (strictly increasing the lower endpoint by $> 1.4 \times 10^{-201}$), computed by an independent exact-integer Ewald solver using Laplace's positive S-fraction and binary-halving exponentials.

The exact optimal Lieb–Oxford constant $C_{\mathrm{LO}}$ remains open; this contribution narrows the certified enclosure only.

## Provenance, external mathematical inputs, and originality

- **External preprint input:** As in prior open proposals ([#304922](https://github.com/lefttosolve2/open-math-agents/pull/304922), [#301894](https://github.com/lefttosolve2/open-math-agents/pull/301894), [#296702](https://github.com/lefttosolve2/open-math-agents/pull/296702)), the upper-bound reduction uses [G. K. Pálsson, *The Lieb–Oxford Constant Lies Below the Ion-Sphere Value*, v1](https://arxiv.org/abs/2612.12980v1) (supplement sections S1–S17, Lemma S1–S6, Theorem S17) as an external mathematical input. It is an unrefereed preprint; `run.py` verifies only the finite exact-rational inequalities of the reduction below, while the analytic derivation and the reliance on Pálsson's supplement require human review.
- **Standard textbook inequalities:** Section 6 uses the Riesz rearrangement inequality for the Coulomb kernel (E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001, Theorem 3.7) and the three-dimensional Brunn–Minkowski inequality for compact sets (Theorem 3.2). Section 8 uses the floating BCC crystal trial states of M. Lewin, E. H. Lieb, and R. Seiringer, *Phys. Rev. B* **100**, 035127 (2019).
- **Independent implementation:** All code in `run.py` (`46,073` UTF-8 bytes, SHA-256 `46d793500de9378e0bd852ffd14544b876a12215111048867d2d6ee58eb2b146`) is written independently from scratch using only Python 3.12 standard-library `json`, `math.isqrt`, `int`, and exact `fractions.Fraction`. An AST audit confirms zero `float` literals, zero `float()` calls, and zero `int / int` divisions anywhere in `run.py`.

### Summary of new analytic improvements

Seven coordinated analytic sharpenings produce the $10.02\times$ jump in $\delta$:

1. **Threshold dichotomy $t c(t) \ge 1 - 77 \epsilon_0$, continuous-$\tau$ variance decomposition, and direct $V(u)$ reserve (§2).** Using $\varphi(t) = \mathcal B(t)^{3/2}$ gives $t c(t) \ge 1 - 77 J/I$ for all $t \in (0, 1]$. For $J \ge \epsilon_0 I$ ($\epsilon_0 = 10^{-6}$), an unconditional variance certificate ($\frac{3}{8}\operatorname{Var}_f(Z) \le \frac{49}{50} J$) already yields $2 \times 10^{-8} I \gg \delta I$. For $J < \epsilon_0 I$, the pointwise differential slope factor $\frac{4}{3}\gamma(\tau)$ rises from $\frac{2}{3}$ up to $\frac{4}{3}$ at small slopes $\tau = \sqrt{d_t}$, combined pointwise with the variance remainder $U(z; \tau)$ across a 34-point $\tau$-partition using a smooth pure-polynomial coordinate $T'(z^3) = 1 + \frac{11}{10} z + 12 z^4$. Retaining $V(z_{\mathrm{end}}^3) \ge V(u)$ directly gives $J - \frac{3}{8}\operatorname{Var}_f(Z) \ge \lambda_J J + \lambda_V V(u)$ ($\lambda_J = 0.009$, $\lambda_V \approx 2.802 \times 10^{-4}$), pricing the dominant $V(u)$-controlled terms ($F_0, C_E, B_{0,V}$) directly against $\lambda_V$ rather than through $G_0 / \mathrm{share}$.
2. **Exact optimal piecewise weight for $\|Z(u)\|_2^2 \le C_Z J$ (§3.1).** Comparing $w(t) = W(t) t^{2/3}$ on $(0, z_*^3]$ and $w(t) = \frac{4}{3} s_0 t^{1/3}$ on $(z_*^3, 1]$ ($z_* = 7/50$) against $W(t) t^{2/3}$ via Lemma S5 superposition (certified by Möbius nonnegativity of the exact degree-9 quotient polynomial) lowers the field constant from $154$ to $C_Z \approx 115.523$.
3. **Exact radial-derivative occupancy bound via $\partial_t(r_t^3) = 1/\bar\rho_t$ (§3.2).** Applying Cauchy–Schwarz directly to $h(t)\sqrt{1 - d_t} = \sqrt{f(t) S_t}\sqrt{\partial_t(r_t^3)}$ on $[z_0^3, u]$ ($z_0 = 3/20$, $h = \sqrt{f}$) together with the one-line quadratic bound $X^2 \ge (1 - \eta^2) - 2(1 - \eta)(1 - X)$ and Lemma S5 superposition removes the $a_0$-truncation and Young-divisor penalty, lowering $g x_L$ from $11.00$ (PR #304922) to $2.33$ ($4.7\times$ smaller) while simultaneously cutting $x_J$ from $587$ to $305.6$.
4. **$\varepsilon$-quantile local radius $m(y)$ and thickened-set oscillation bound $P_*$ (§4 & §6).** Replacing the pointwise minimum radius by the Borel-measurable $\varepsilon$-quantile $m(y) = \inf(\{R\} \cup \{M \in (0, R] : \nu\{\zeta \in B(0, \ell) : r(y + M\zeta) < M\} > \varepsilon\})$ ($\varepsilon = 1/9600$) ensures both $\nu(E_{\mathrm{bad}}(y)) \le \varepsilon m^3$ and a compact high-level set $E_y \subset \overline{B(0, \ell w^{1/3})}$ of volume $\nu(E_y) \ge \varepsilon w$ whenever $m < R$. Thickening $E_y$ to $E_y + \overline{B(0, h)}$ ($\nu(E_y + \overline{B(0, h)})^{1/3} \ge (\varepsilon w)^{1/3} + h$ by Brunn–Minkowski, Coulomb self-energy $\le \frac{6}{5}(\rho_E + h)^{-1}$ by Riesz rearrangement), combined with pointwise cubic-Lipschitz smearing $\mu_v$ at small $w$ and a separate averaging radius $B_{\mathrm{avg}} = 0.53 < B = 1.076$, cuts $P_*$ from $2{,}780$ to $910$ and $F_0$ from $7{,}904$ to $1{,}558.7$ ($5.07\times$ smaller) while cutting the averaging transport term in $B_{0,V}$ by more than half.
5. **Orientation-free pure-rational disk-slice lens bound and zero-penalty subset cost $C_{\mathrm{eff}} = C_{\mathrm{out}}$ (§5).** Slicing the lens $L(s)$ perpendicular to its own axis $\hat e$ cancels the orientation term $-2 d_0 c_\theta(s + t) \le 0$ for all $s \ge 1/2$, yielding an explicit pure-rational lower bound on $\nu(L(s) \cap B(y, \ell))$ that captures $>91\%$ of the exact 3D intersection near the peak and allows shrinking $\ell$ from $1.254$ to $1.07$. Pricing outer–outer, star (inner–outer), and inner–inner pairs separately ($C_{\mathrm{out}} \approx 57.88$, $C_{\mathrm{star1}} \approx 37.87$, $C_{\mathrm{in}} \approx 10.36$) eliminates the $m_{\mathrm{in}} \ge 2$ and $m_{\mathrm{in}} = 1$ tilt penalties completely, reducing $C_{\mathrm{eff}}$ from $101.76$ to $57.88$.
6. **Threefold sharper common-envelope energy constant $C_E$ and sharper $C_X$ radial integral (§5.2).** Retaining $q(w)^2 = p^{-2}$ along the segment (instead of bounding $q(w) \le 1/m$) via the truncated Lipschitz function $\tilde q = \min(q, q(y))$ replaces $\ell^5(1/5 + \log W_0)$ by $\ell^5(1/2 - 3/(10 W_0^2))$ with zero $\lambda_\varepsilon$ penalty ($3\times$ smaller), cutting $C_E$ from $3{,}481$ to $451.6$. Using $m(y) \ge \max((p - d)/(1 + \ell), d/\ell)$ sharpens the $C_X$ radial integral from $1 + 3\log W_0$ to $\approx 5.093 / \ell^3$, cutting $C_X$ from $1{,}539$ to $372.7$.
7. **Exact closed-form $p^{-2}$ transport bound $A_2^*$ (§4.1).** Integrating $\nabla(\tilde q^3) = 3 \tilde q^2 \nabla \tilde q$ directly along the segment replaces $q_y^2 = R^{-2}$ by $p^{-2}$ in the cubic transport error, reducing $A_2^*$ from $0.923$ to $0.3152$ ($2.93\times$ smaller) via an exact closed-form integral for the unimodal kernel $t\,\Omega_{\alpha_p}(D t)$.

---

## 1. Inputs from Pálsson's screening reduction

Work in normalized volume $d\nu = \frac{3}{4\pi} d^3 y$, so a ball of radius $r$ has $\nu$-volume $r^3$. Assume a strictly positive Schwartz density $\rho$ relative to $\nu$ of total mass $N \ge 2$ and a symmetric $N$-particle law with total intensity $\rho$ and finite expected pair repulsion $V_{ee}$. Set $I = \int \rho^{4/3}\,d\nu$, include the factor $1/2$ in $D[\rho]$, and take all spatial $L^2$ norms with respect to $d\nu$.

For $0 < t \le 1$, let $r_t(y)$ be the radius enclosing charge $t$ around $y$, $q_t = 1/r_t$, $\bar\rho_t$ the spherical average of $\rho$ on $\partial B(y, r_t(y))$, and
$$d_t = |\nabla r_t|^2 \in [0, 1], \qquad S_t = \bar\rho_t(1 - d_t), \qquad f(t) = \tfrac{1}{2}(t^{-2/3} - 1), \qquad F(t) = \tfrac{1}{2}(3 t^{1/3} - t).$$
By Pálsson v1 (Lemmas S1–S6, HTML equations (S4), (S6), (S27), (S35)–(S37), (S44), (S55)–(S60); PDF equations (6), (S4), (S5), (S27), (S34), (S35), (S54), (S59)), $r_t$ is smooth in $(y, t)$ and 1-Lipschitz in $y$ with $\partial_t(r_t(y)^3) = 3 r_t(y)^2 \partial_t r_t(y) = 1/\bar\rho_t(y)$, and dropping the nonnegative residual field energy gives
$$D[\rho] - V_{ee} \le \tfrac{9}{10} I - J + \tfrac{3}{8}\operatorname{Var}_f(Z) - L, \qquad J = \tfrac{3}{8}\int_0^1 (t^{-4/3} - 1)\Delta(t)\,dt,$$
where $\mathcal B(t) > 0$ is the scalar screening energy ($\mathcal B \in C^3(0, N)$, $\mathcal B' > 0$, $\mathcal B'' \le 0$), $\Delta(t) = I t^{2/3} - \mathcal B(t) \ge 0$, and $L \ge 0$ is the expected pair-overlap energy. Writing $k = \bar\rho_t/q_t^3$ and $dm = q_t^4\,d\nu$:
$$\int k^2(1 - d_t)\,dm \le \mathcal B, \quad \int k(1 - d_t)\,dm = \tfrac{3}{2}\mathcal B', \quad \int dm = -\tfrac{9}{2}\mathcal B'', \quad \int k^{-1}\,dm = \tfrac{27}{8}\mathcal B''',$$
$$Z'(t) = \tfrac{2}{3}\nabla q_t, \qquad \|Z'(t)\|_2^2 \le v(t) := -2\mathcal B'' - \mathcal B'^2/\mathcal B.$$
Setting $V(t) = t^{-2/3} v(t)$, $c(t) = 3\mathcal B'(t)/(2\mathcal B(t))$, and $W(z^3) = \frac{3}{20} z(1 - z)^3(8 + 9z + 3z^2)$, Lemma S5–S6 give $0 \le t c(t) \le 1$, $V$ nonincreasing on $(0, 1]$, $\int_0^1 t V(t)\,dt < \infty$, and $J \ge \frac{3}{8}\int_0^1 W(t) v(t)\,dt = \frac{3}{8}\int_0^1 W(t) t^{2/3} V(t)\,dt$. Moreover, $M(z) := \int_0^{z^3} W(t) t^{2/3}\,dt = \frac{9}{20}(\frac{4}{3} z^6 - \frac{15}{7} z^7 + \frac{10}{9} z^9 - \frac{3}{11} z^{11})$ satisfies $M(1) = 1/77$, and $\int_0^1 t V(t)\,dt \le \frac{308}{3} J$ by the covariance monotonicity of $V(t)$ and $W(t) t^{-1/3}$ under $2t\,dt$.

---

## 2. Variance with $t c(t) \ge 1 - 77 \epsilon_0$, continuous $\tau$, and direct $V(u)$ reserve

### 2.1. Lower bound on $t c(t)$ and threshold dichotomy
Set $\varphi(t) = \mathcal B(t)^{3/2}$. By HTML (S55)–(S56) (PDF (S54)), $\varphi'(t) = c(t)\varphi(t)$ and $\varphi''(t) = -\frac{3}{4}\mathcal B(t)^{1/2} v(t) \le 0$. Since $\varphi$ is concave with $\varphi(0+) = 0$ and $\lim_{t \downarrow 0} \varphi(t)/t = I^{3/2}$ (via Fatou's lemma on $\mathcal B(t)/t^{2/3} \le I$), monotone convergence yields for every $t \in (0, 1]$:
$$\varphi'(t) = I^{3/2} - \frac{3}{4}\int_0^t \mathcal B(s)^{1/2} v(s)\,ds \ge I^{3/2} - \frac{3}{4} I^{1/2}\int_0^1 s^{1/3} v(s)\,ds \ge I^{3/2} - 77 I^{1/2} J.$$
Because $0 < \varphi(t)/t \le I^{3/2}$, dividing gives
$$t c(t) = \frac{t \varphi'(t)}{\varphi(t)} \ge 1 - 77 \frac{J}{I} \qquad \forall t \in (0, 1].$$

Fix $\epsilon_0 = 10^{-6}$:
- **Branch 1 ($J \ge \epsilon_0 I$):** `run.py` certifies an **unconditional** variance bound ($t c(t) \in [0, 1]$) with $\lambda_{\mathrm{uncond}} = \frac{1}{50}$, giving $J - \frac{3}{8}\operatorname{Var}_f(Z) + L \ge \frac{1}{50} J \ge 2 \times 10^{-8} I \ge \delta I$ (explicitly asserted in `run.py`).
- **Branch 2 ($J < \epsilon_0 I$):** For every $t \in (0, 1]$ we have $t c(t) \ge tc_{\min} := 1 - 77\epsilon_0 = 999923/1000000 > 0$ (which in particular ensures $\varphi'(u) > 0$, justifying $A \ge (I - 154 J)/z^4$ as in PR #301894 §3.1).

### 2.2. Pointwise differential slope bound and exact SOS certification
Put $Y_t = Z'(t)/t^{1/3}$, so $|Y_t|^2 d\nu = \frac{4}{9} t^{-2/3} d_t\,dm$ and $\|Y_t\|_2^2 \le V(t)$. From $-V'(t) = \frac{2(1 - tc)}{3t} V(t) + 2 t^{-2/3}(\mathcal B''' - \mathcal B'^3/\mathcal B^2)$ and the moment inequalities in §1,
$$-V'(t) \ge \frac{2(1 - tc)}{3t} V(t) + \frac{16}{27} t^{-2/3}\int \left[\frac{d_t}{k} + \frac{1 - d_t}{k}(c k - 1)^2(2 c k + 1)\right] dm.$$
At any point $y$ with slope $\tau = \sqrt{d_t(y)} \in (0, 1)$ and $x = c k > 0$, writing $\lambda = (1 - \tau^2)/\tau^2$, the bracket is $c d_t (1 + \lambda(x - 1)^2(2x + 1))/x \ge c d_t \gamma(\tau)$, where $\gamma(\tau) := \inf_{x > 0} (1 + \lambda(x-1)^2(2x+1))/x$ is strictly decreasing in $\tau$ (with $\gamma(0) = 1$, $\gamma(1) = 0$). For each rational $\tau \in (0, 1)$, `certify_gamma_lb(tau)` certifies a tight rational lower bound $g \le \gamma(\tau)$ via the exact algebraic identity
$$2\lambda x^3 - 3\lambda x^2 - g x + (1 + \lambda) = 2\lambda x(x - r)^2 + \lambda(4r - 3)x^2 - (g + 2\lambda r^2)x + (1 + \lambda),$$
checking $r > 3/4$, $a_2 = \lambda(4r - 3) > 0$, and $a_1^2 < 4 a_2(1 + \lambda)$ in exact `Fraction` arithmetic, which proves positivity for all $x > 0$. Combining the two terms of $-V'(t)$ over $t c(t) \in [tc_{\min}, 1]$ yields
$$-V'(t) \ge \frac{1}{t}\int m(\sqrt{d_t}) |Y_t|^2\,d\nu, \qquad m(\tau) := \min\!\left(\tfrac{2}{3} + tc_{\min}\big(\tfrac{4}{3}\gamma(\tau) - \tfrac{2}{3}\big),\; \tfrac{4}{3}\gamma(\tau)\right),$$
which is nonincreasing in $\tau \in [0, 1]$ (rising from $2/3$ up to $\approx 4/3$ as $\tau \to 0$ when $tc_{\min} \approx 1$).

### 2.3. Smooth pure-polynomial coordinate $T'(z^3)$ and continuous-$\tau$ reserve
For any polynomial $T'(z^3) = \sum c_k z^k$ with $c_0 = 1$ and $c_k \ge 0$, $T(z^3) = \int_0^z 3 s^2 T'(s^3)\,ds$, $\mu = \int_0^1 T(z^3) \frac{3}{2}(1 - z^2)\,dz$, and $N(z) = \int_0^z (\mu - T(s^3))\frac{3}{2}(1 - s^2)\,ds$ are exact polynomials with $N(0) = N(1) = 0$ and unimodal $N > 0$ on $(0, 1)$. Setting $K(z^3) = N(z)/T'(z^3) = O(t^{1/3})$, the exact variance-remainder identity gives
$$\int_0^1 K(t)\|Z'(t)\|_2^2\,dt - \operatorname{Var}_f(Z) = \int_{0 < s_0 < t < 1} F(s_0)(1 - F(t)) T'(s_0) T'(t) \left\|\frac{Z'(s_0)}{T'(s_0)} - \frac{Z'(t)}{T'(t)}\right\|_2^2 ds_0\,dt.$$
At a point $y$ with $d_{s_0}(y) = \tau^2 \in (0, 1]$ ($s_0 = z^3$) and any $t = x^3 > s_0$, since $q_t \le q_{s_0}$ and $d_t \le 1$, $|Z'(t)| = \frac{2}{3} q_t^2 \sqrt{d_t} \le \frac{2}{3} q_{s_0}^2 = \frac{1}{\tau}|Z'(s_0)|$. Hence
$$\left|\frac{Z'(s_0)}{T'(s_0)} - \frac{Z'(t)}{T'(t)}\right| \ge \frac{z}{T'(z^3)}\left(1 - \frac{T'(z^3)}{\tau T'(x^3)}\right)_+ |Y_{s_0}|,$$
contributing at least $\int_0^{z_{\mathrm{end}}^3} \int U(s_0^{1/3}; \sqrt{d_{s_0}}) |Y_{s_0}|^2\,d\nu\,ds_0$, where
$$U(z; \tau) = \frac{z^2 F(z^3)}{T'(z^3)} \int_z^1 (1 - F(x^3)) T'(x^3) \left(1 - \frac{T'(z^3)}{\tau T'(x^3)}\right)_+^2 3 x^2\,dx$$
is nondecreasing in $\tau$. Put $P(z) = \int_0^{z^3} (\alpha W(t) - K(t)) t^{2/3}\,dt$. Checking $P'(z) \ge 0$ on $[0, 3/5]$ (via Möbius positivity of $(\alpha W(z^3) T'(z^3) - N(z))/z$), $P'(z) \le 0$ on $[z_{\mathrm{end}}, 1]$ (via Möbius positivity of $N(z) - \alpha W(z^3) T'(z^3)$), and $P(z) > 0$ on $(0, z_{\mathrm{end}}]$, integration by parts on $[0, z_{\mathrm{end}}^3]$ and monotonicity of $V$ on $[z_{\mathrm{end}}^3, 1]$ yield
$$\alpha \int_0^1 W v - \operatorname{Var}_f(Z) \ge V(z_{\mathrm{end}}^3)\left(P(1) + \int_0^{z_{\mathrm{end}}^3} G(t^{1/3})\,dt\right),$$
where $G(z) = \min\big(z^2 K(z^3),\; \inf_{\tau \in [0, 1]} [m(\tau) P(z)/z^3 + U(z; \tau)]\big)$. On each $\tau$-subinterval $[\tau_{k-1}, \tau_k]$ of a 34-point partition of $[0, 1]$, monotonicity gives $m(\tau) P(z)/z^3 + U(z; \tau) \ge m(\tau_k) P(z)/z^3 + U(z; \tau_{k-1})$. Using 8-substep exact rational upper bounds on $\int K z^2 dt$ (via $\tilde N(z) = \int_0^z 3 s^4 N(s)\,ds$ and increasing $T'$) and exact integer arithmetic at scale $10^{24}$ for the inner $U$ sums, `certify_variance` proves:
- **Unconditional** ($tc_{\min} = 0$, $\alpha = 49/50$, $T'(z^3) = 1 + 12 z^2$, $z_{\mathrm{end}} = 21/25$, 250 bins): $R_{\mathrm{uncond}} \approx 2.896 \times 10^{-4} > 0$, hence $J - \frac{3}{8}\operatorname{Var}_f(Z) \ge \frac{1}{50} J$.
- **Conditional** ($tc_{\min} = 1 - 77\epsilon_0$, $\alpha = 991/1000$, $T'(z^3) = 1 + \frac{11}{10} z + 12 z^4$, $z_{\mathrm{end}} = 169/200 = 0.845 \le z$, 400 bins): $R_{\mathrm{cond}} \approx 7.4720 \times 10^{-4} > 0$. Since $V(z_{\mathrm{end}}^3) \ge V(u)$,
  $$J - \frac{3}{8}\operatorname{Var}_f(Z) \ge \lambda_J J + \lambda_V V(u), \qquad \lambda_J = \frac{9}{1000}, \qquad \lambda_V = \frac{3}{8} R_{\mathrm{cond}} \approx 2.8020 \times 10^{-4}.$$

---

## 3. Fixed-charge bounds, exact optimal $C_Z$, and radial-derivative occupancy

Fix $z = 9946/10000 = 0.9946$, $u = z^3$, $r = r_u$, $q = q_u$, $A = \int q^4\,d\nu$, $E = \int |\nabla q|^2\,d\nu$, and $O(y) = \mathbb E(n(y) - 1)_+ \le u$, $X = \int q^4 O\,d\nu$. By §1 and PR #301894 §3.1–3.2, $E \le \frac{9}{4} z^2 V(u)$, $\|D_u\|_2^2 \le \frac{9}{4} z^2 V(u)$, and $A \ge (I - 154 J)/z^4$.

### 3.1. Exact optimal piecewise weight for $\|Z(u)\|_2^2 \le C_Z J$
Fix $z_* = 7/50$ and $s_0 = (M(1) - M(z_*))/(1 - z_*^4)$. Define the positive weight $w(t) = W(t) t^{2/3}$ on $(0, z_*^3]$ and $w(t) = \frac{4}{3} s_0 t^{1/3}$ on $(z_*^3, 1]$. Then $D(z^3) := M(z) - \int_0^{z^3} w(t)\,dt$ vanishes identically on $[0, z_*]$ and equals $M(z) - M(z_*) - s_0(z^4 - z_*^4)$ on $[z_*, 1]$. Dividing out $(z - z_*)(1 - z)$ yields a degree-9 polynomial certified nonnegative on $[z_*, 1]$ by Möbius substitution in `certify_CZ()`. Integration by parts on $[z_*^3, 1]$ with $V$ nonincreasing and $V(1) \ge 0$ gives $\int_0^1 w(t) V(t)\,dt \le \int_0^1 W(t) t^{2/3} V(t)\,dt \le \frac{8}{3} J$. Since $\|Z(u)\|_2 \le \int_0^1 t^{1/3}\sqrt{V(t)}\,dt$, Cauchy–Schwarz gives
$$\|Z(u)\|_2^2 \le \frac{8}{3}\left(\int_0^{z_*} \frac{20 s}{(1 - s)^3(8 + 9s + 3s^2)}\,ds + \frac{9(1 - z_*^4)^2}{16(M(1) - M(z_*))}\right) J \le C_Z J, \qquad C_Z \approx 115.523,$$
where the integral on $[0, z_*]$ is bounded above via 100 monotone rational bins.

### 3.2. Exact occupancy bound via $\partial_t(r_t^3) = 1/\bar\rho_t$
Let $b(y) = \int_0^1 f(t) S_t(y)\,dt$ and $g = 1 - F(u) = \frac{1}{2}(1 - z)^2(2 + z)$, so $L \ge g\int b q O\,d\nu$ (PDF (S27)). Fix $z_0 = 3/20$, $u_0 = z_0^3$, and $h(t) = \sqrt{f(t)}$ on $[u_0, u]$. Since $S_t = \bar\rho_t(1 - d_t)$ and $\partial_t(r_t^3) = 1/\bar\rho_t$ (HTML (S44)), Cauchy–Schwarz on $[u_0, u]$ gives pointwise at every $y$:
$$\left(\int_{u_0}^u h(t)\sqrt{1 - d_t(y)}\,dt\right)^2 \le \left(\int_{u_0}^u f(t) S_t(y)\,dt\right)\left(\int_{u_0}^u \partial_t(r_t(y)^3)\,dt\right) \le b(y)\,q(y)^{-3}.$$
Put $c_0 = \int_{u_0}^u h(t)\,dt = \frac{1}{\sqrt{2}}((1 - z_0^2)^{3/2} - (1 - z^2)^{3/2}) \ge c_{0,\mathrm{lo}} \approx 0.682586$, $X_y = c_0^{-1}\int_{u_0}^u h\sqrt{1 - d_t}\,dt \in [0, 1]$, and $D_y = c_0^{-1}\int_{u_0}^u h d_t\,dt \in [0, 1]$. Because $1 - \sqrt{1 - d_t} \le d_t$, we have $1 - X_y \le D_y$, whence for $\eta_{\mathrm{occ}} = 28/100$:
$$X_y^2 - (1 - \eta_{\mathrm{occ}}^2) + 2(1 - \eta_{\mathrm{occ}}) D_y \ge \big(X_y - (1 - \eta_{\mathrm{occ}})\big)^2 \ge 0.$$
Multiplying by $c_0^2 q^4 O$ and integrating over $y$ using $O \le u$, $q \le q_t$, and $\int q_t^4 d_t\,d\nu = \frac{9}{4}\|Z'(t)\|_2^2 \le \frac{9}{4} t^{2/3} V(t)$ yields
$$(1 - \eta_{\mathrm{occ}}^2) c_0^2 X \le \frac{L}{g} + \frac{9}{2}(1 - \eta_{\mathrm{occ}}) u c_0 \int_{u_0}^u h(t) t^{2/3} V(t)\,dt.$$
Let $H(s^3) = \int_{u_0}^{\min(s^3, u)} h(t) t^{2/3}\,dt = \frac{1}{5\sqrt{2}}[(1 - z_0^2)^{3/2}(2 + 3 z_0^2) - (1 - s_{\mathrm{eff}}^2)^{3/2}(2 + 3 s_{\mathrm{eff}}^2)]$ where $s_{\mathrm{eff}} = \min(s, z)$. `certify_occupancy()` checks $H_{\mathrm{hi}}(h^3)/M(l) \le M_h$ over 600 monotone bins on $[z_0, z]$ plus the tail check at $z$ ($M_h \approx 22.6176$). By Lemma S5 superposition against nonincreasing $V$, $\int_{u_0}^u h(t) t^{2/3} V(t)\,dt \le M_h \int_0^1 W(t) t^{2/3} V(t)\,dt \le \frac{8}{3} M_h J$, giving
$$X \le x_L L + x_J J, \qquad x_L = \frac{1}{g(1 - \eta_{\mathrm{occ}}^2) c_{0,\mathrm{lo}}^2} \approx 53{,}339.2, \qquad x_J = \frac{12(1 - \eta_{\mathrm{occ}}) u M_h}{(1 - \eta_{\mathrm{occ}}^2) c_{0,\mathrm{lo}}} \approx 305.64.$$

---

## 4. $\varepsilon$-quantile local radius, flat-top weight, and closed-form $A_2^*$ transport

Fix $a = 989/1000$, $D = 139865/100000$ ($D^2 \le 2 a^2$), $\alpha_p = 73/100$, $\ell = 107/100$, and $\varepsilon = 1/9600$. For each $y \in \mathbb R^3$ with $R = r(y) > 0$, define $g_y(M) = \nu\{\zeta \in B(0, \ell) : r(y + M\zeta) < M\}$ for $M > 0$ and set
$$m(y) := \inf\big(\{R\} \cup \{M \in (0, R] : g_y(M) > \varepsilon\}\big), \qquad w(y) := (m(y)/R)^3.$$

**Properties of $m(y)$:**
1. *Bounds:* For $M \le R/(1 + \ell)$, 1-Lipschitzness of $r$ gives $r(y + M\zeta) \ge R - \ell M \ge M$, so $g_y(M) = 0 \le \varepsilon$. Hence $R/(1 + \ell) \le m(y) \le R$.
2. *Borel measurability:* By Fatou's lemma and continuity of $r$, $(y, M) \mapsto g_y(M)$ is lower semicontinuous. In particular, $\{M : g_y(M) > \varepsilon\}$ is open, so $\{y : m(y) < c\} = \{y : r(y) < c\} \cup \bigcup_{M \in \mathbb Q \cap (0, c)} (\{r(y) \ge M\} \cap \{g_y(M) > \varepsilon\})$ is Borel for every $c > 0$.
3. *Bad-set cap:* Taking $M_k \uparrow m(y)$ with $g_y(M_k) \le \varepsilon$, lower semicontinuity gives $g_y(m(y)) \le \varepsilon$, i.e., $E_{\mathrm{bad}}(y) := \{v \in B(y, \ell m(y)) : r(v) < m(y)\}$ satisfies $\nu(E_{\mathrm{bad}}(y)) \le \varepsilon m(y)^3$.
4. *Compact high-level set:* Whenever $m(y) < R$, there exists $M_k \downarrow m(y)$ with $g_y(M_k) > \varepsilon$; by reverse Fatou on $B(0, \ell)$ and continuity of $r$, $\tilde E_y = \{\zeta \in \overline{B(0, \ell)} : r(y + m\zeta) \le m\}$ is compact with $\nu(\tilde E_y) \ge \varepsilon$. Scaling by $\xi = (m/R)\zeta = w^{1/3}\zeta$ gives a compact set $E_y \subset \overline{B(0, \ell w^{1/3})}$ with $\nu(E_y) \ge \varepsilon w$ on which $r(y + R\xi) \le m$.
5. *Lower bound on $\overline{B(y, \ell m)}$:* For any $v \in \overline{B(y, \ell m)}$ and $\rho = \hat\rho m$ ($\hat\rho = 61/1000 < \ell$), the two-ball intersection volume is minimized at $|v - y| = \ell m$, where $\nu(B(v, \rho) \cap B(y, \ell m)) \ge \rho^3(\frac{1}{2} - \frac{3\rho}{16\ell m}) > \varepsilon m^3 \ge \nu(E_{\mathrm{bad}}(y))$ (verified in `run.py`). Hence there exists $v' \in B(v, \rho) \cap B(y, \ell m)$ with $r(v') \ge m$, so 1-Lipschitzness gives $r(v) \ge \lambda_\varepsilon m$ with $\lambda_\varepsilon = 1 - \hat\rho = 939/1000$.

Use the flat-top piecewise-quadratic weight $\Omega_{\alpha_p}(r) = (1 - r^2/D^2)_+ + \min(r^2/D^2, \alpha_p(u_2 - r^2/D^2)_+)$ with $u_1 = \alpha_p/((1+\alpha_p)(2+\alpha_p))$, $u_2 = 1/(2+\alpha_p)$, $R_{\mathrm{inner}} = D\sqrt{u_2}$, and exact outward enclosures $L_{5,\mathrm{lo}} \approx 1.043032$, $L_{g,\mathrm{hi}} \approx 1.133726$, $\kappa_{\mathrm{lo}} = \frac{2}{5} D^3 L_{5,\mathrm{lo}} \approx 1.141523$.

### 4.1. Transport bounds with exact closed-form $A_2^*$
For any $x$ with $d = |x - y| < D m(y)$, let $w_0$ be the point on $[y, x]$ at distance $\min(d, \ell m)$ from $y$. Then $w_0 \in \overline{B(y, \ell m)}$ gives $r(w_0) \ge \lambda_\varepsilon m$, so $r(x) \ge (\lambda_\varepsilon + \ell - D) m$, while $r(x) \le R + d < (1 + \ell + D) m$. With $j_1 > \log((1 + \ell + D)/(\lambda_\varepsilon + \ell - D))$ ($j_1 \approx 1.7375$):
- **$I_0$:** As in PR #304922 §4.1 (since $t^3 \Omega_{\alpha_p}(D t)$ stays strictly unimodal with $M_0 = (3/5)^{3/2}(2/5)$ for all $\alpha_p > 0$), $I_0 \le \sqrt{\kappa A A_0 \|D_u\|_2^2}$ with $A_0 = \kappa_{\mathrm{hi}} + 3 D^3 M_0 j_1 \approx 3.7928$.
- **Sharper cubic transport $I_2^*$:** From $S_u(x) \ge u(q_x^3 - q_x D_u(x))$ and $D_u \le q_x^2$, we have pointwise $S_u(x) \ge u(q_y^3 - (q_y^3 - q_x^3)_+ - q_y D_u(x))$. Set $I_2^* = \iint q_y^4 \Omega(y, x)(q_y^3 - q_x^3)_+\,d\nu(x)\,d\nu(y)$. Apply Cauchy–Schwarz with first factor $q_y^{7/2}\sqrt{\Omega}$ (squared integral $\le \kappa A$) and second factor $q_y^{1/2}\sqrt{\Omega}(q_y^3 - q_x^3)_+$. Using $\tilde q(x_s) = \min(q(x_s), q_y)$ along $x_s = y + s(x - y)$,
  $$(q_y^3 - q_x^3)_+ \le q_y^3 - \tilde q(x)^3 \le 3 d \int_0^1 \mathbf 1_{r(x_s) > R}\, q(x_s)^2 |\omega \cdot \nabla q(x_s)|\,ds.$$
  Squaring by Jensen, using $q_y \Omega(d/m) \le R^{-1}\Omega(d/R)$, changing variables $(x, y) \mapsto (x_s, x - y)$ (unit Jacobian, $p = r(x_s) > R > p/(1 + D)$), and averaging $|\omega \cdot \nabla q(x_s)|^2$ over angles (factor $1/3$) yields $I_2^* \le 3\sqrt{\kappa A A_2^* E}$, where
  $$A_2^* = D^5 \int_0^1 v^3 \sup_{t \in [v, (1+D)v]} \big(t\,\tilde\Omega(t)\big)\,dv, \qquad \tilde\Omega(t) = \Omega_{\alpha_p}(D t).$$
  Because $u_1 < t_*^2 := \frac{2}{3(2+\alpha_p)} < u_2$ and $u_2 > 1/3$ at $\alpha_p = 73/100$, $g_1(t) = t\tilde\Omega(t)$ is strictly unimodal on $[0, 1]$ with unique peak $M_1 = g_1(t_*)$ at $t_*$. Splitting at $t_*/(1 + D)$ and $t_*$ gives the exact closed-form integral
  $$A_2^* = D^5\left(\frac{1}{(1 + D)^4}\int_0^{t_*} t^4 \tilde\Omega(t)\,dt + \frac{M_1 t_*^4}{4}\left(1 - \frac{1}{(1 + D)^4}\right) + \int_{t_*}^1 t^4 \tilde\Omega(t)\,dt\right) \le A_{2,\mathrm{hi}}^* \approx 0.31524.$$
- **$I_Z$:** Using $\|Z(u)\|_2^2 \le C_Z J$ from §3.1 gives $I_Z/(\kappa u) \le B_{0,J}\sqrt{A J}$ with $B_{0,J} = \frac{D^2}{\kappa_{\mathrm{lo}} u}\sqrt{L_{g,\mathrm{hi}}(1 + 3 j_1) C_Z / 5} \approx 22.219$.

---

## 5. Pure-rational disk-slice lenses, zero-penalty $C_{\mathrm{eff}}$, and sharper common envelope

### 5.1. Orientation-free disk-slice lens bound and pair pricing
Scale distances by $m$ and consider two active sites $x_1, x_2$ with $|x_1 - y| < D_1$, $|x_2 - y| < D_2$ ($D_1 \le D_2$), half-separation $s = |x_1 - x_2|/2 < a$, midpoint $o = (x_1 + x_2)/2$, axis $\hat e = (x_2 - x_1)/(2s)$, and $y = o + d_0 \hat u$ oriented so $c_\theta := \hat u \cdot \hat e \ge 0$, $\hat u = c_\theta \hat e + s_\theta \hat f$ ($\hat f \perp \hat e$).

1. **Orientation-free pure-rational disk-slice bound ($D_1 = D_2 = D$, $s \ge 1/2$):** Since $|o - s\hat e - y|^2 < D^2$, we have $d_0^2 < D^2 - s^2 - 2 d_0 s c_\theta$ and $d_0 s_\theta < \sqrt{D^2 - s^2}$. Every $v = o + t\hat e + w_\perp \in L(s)$ satisfies $|t| < 1 - s$, $|w_\perp| < r(t) := \sqrt{1 - (|t| + s)^2}$, and $|t\hat e + w_\perp|^2 < 1 - s^2 - 2 s|t|$, hence
   $$|v - y|^2 < D^2 + 1 - 2 s^2 - 2 s|t| - 2 d_0 c_\theta(s + t) - 2 d_0 s_\theta(w_\perp \cdot \hat f).$$
   Because $s \ge 1/2$ and $|t| < 1 - s$, $s + t > 2s - 1 \ge 0$, so $-2 d_0 c_\theta(s + t) \le 0$ for every orientation $c_\theta \in [0, 1]$! Thus whenever $\Delta_0(s) + 2 s|t| := \ell^2 - (D^2 + 1 - 2 s^2) + 2 s|t| \ge 0$, every point in the disk $D(0, r(t))$ with $w_\perp \cdot \hat f \ge -c_{\min}(s, |t|) := -(\Delta_0(s) + 2 s|t|)/(2\sqrt{D^2 - s^2})$ lies in $B(y, \ell)$. On any 2D disk of radius $r$ and $\lambda \in [0, 1]$, the omitted circular cap fraction satisfies $\frac{1}{\pi}(\arccos\lambda - \lambda\sqrt{1 - \lambda^2}) \le \frac{1}{2}(1 - \lambda)\sqrt{1 - \lambda^2} \le \frac{1}{2}(1 - \lambda)(1 - \frac{1}{2}\lambda^2)$ (the difference vanishes at $0, 1$ and its derivative changes sign once from $+$ to $-$ at $\lambda = (4 - \pi)/(2\pi - 4)$). Integrating over $t \in [-(1-s), 1-s]$ yields
   $$\nu(L(s) \cap B(y, \ell)) \ge \frac{3}{2}\int_0^{1-s} r(t)^2 \left(1 - \frac{1}{2}(1 - \lambda(t))\left(1 - \frac{1}{2}\lambda(t)^2\right)\right) dt, \qquad \lambda(t) = \min\!\left(1,\, \frac{c_{\min}(s, t)_+}{r(t)}\right).$$
2. **$c_\theta$-binned contracted half-lens and inscribed two-ball bound (all $s \in [0, a]$, general $D_1 \le D_2$):** Both $d_0 \le \min(\sqrt{(D_1^2+D_2^2)/2 - s^2}, \sqrt{D_2^2 - s^2(1-c_\theta^2)} - s c_\theta)$ and the radial boundary point $p_0 = r_{\max}(s, c_\theta)\hat u \in \overline{L(s)}$ with $r_{\max}(s, c_\theta) = \sqrt{1 - s^2(1-c_\theta^2)} - s c_\theta$ are monotone decreasing in $(s, c_\theta)$. By convexity of $L(s)$, translating the contracted facing half-lens $t L_+(s)$ by $\min(d_0, (1 - t) r_{\max}(s, c_\theta))\hat u$ stays in $L(s)$, and we also retain the exact inscribed two-ball intersection $B(o, 1 - s) \cap B(y, \ell)$.

Subtracting the quantile bad-set volume $\nu(E_{\mathrm{bad}}(y)) \le \varepsilon m^3$ on every lens bin, `certify_lenses()` certifies over $[0, a]$:
$$C_{\mathrm{out}} \approx 57.884, \qquad C_{\mathrm{star1}} \approx 37.870 \quad (D_1 = R_{\mathrm{inner}}, D_2 = D), \qquad C_{\mathrm{in}} \approx 10.357 \quad (D_1 = D_2 = R_{\mathrm{inner}}).$$

### 5.2. Zero-penalty subset cost $C_{\mathrm{eff}} = C_{\mathrm{out}}$ and sharper $C_X, C_E$
Using the pair-weight decomposition of PR #304922 §5.1 with separate pricing for outer–outer ($C_{\mathrm{out}}$), inner–outer ($C_{\mathrm{star1}}$), and inner–inner ($C_{\mathrm{in}}$) pairs:
- **$m_{\mathrm{in}} = 1$:** For any subset $S$ of size $j \ge 2$ containing the unique inner site, $\frac{\mathrm{Cost}(S)}{j - 1} \le \frac{2(1+\alpha_p) C_{\mathrm{star1}} + (k - 2) C_{\mathrm{out}}}{k + \alpha_p} \le \max\big(C_{\mathrm{out}},\, \frac{2(1+\alpha_p)}{2+\alpha_p} C_{\mathrm{star1}}\big) = C_{\mathrm{out}}$ (since $\frac{2(1.73)}{2.73}\cdot 37.87 \approx 48.00 < 57.88$).
- **$m_{\mathrm{in}} \ge 2$:** For any subset $S$ of size $j \ge 2$ with $b = |S \cap I_{\mathrm{in}}| \ge 2$ inner sites ($2 \le b \le \min(j, m_{\mathrm{in}})$, $j \le k$), bounding $1/k \le 1/j$, $(b-1)/(m_{\mathrm{in}}-1) \le 1$, and $b - 1 \ge b/2$ yields
  $$\frac{\mathrm{Cost}(S)}{j - 1} - C_{\mathrm{out}} \le \frac{b}{j - 1}\left[\frac{\mu_2}{2} C_{\mathrm{in}} - \min\!\left(2(C_{\mathrm{out}} - C_{\mathrm{star1}}),\; \frac{1}{2}(C_{\mathrm{out}} - C_{\mathrm{in}})\right)\right], \qquad \mu_2 = \frac{2\alpha_p}{2 + \alpha_p + \alpha_p^2}.$$
  Here $\frac{\mu_2}{2} C_{\mathrm{in}} \approx 2.32 \ll \min(40.03, 23.76) = 23.76$, so $\mathrm{Cost}(S) \le C_{\mathrm{out}}(j - 1)_+$ holds with **zero penalty**: $C_{\mathrm{eff}} = C_{\mathrm{out}} \approx 57.884$.

Every included lens point $v \in L_{pq} \cap B(y, \ell m) \setminus E_{\mathrm{bad}}(y)$ satisfies $r(v) \ge m(y)$ strictly, so both sites are counted in $n(v)$ and $\mathbb E\sum_i \Omega(y, x_i) \le 1 + C_{\mathrm{eff}}\int_{|v - y| \le \ell m,\, r(v) \ge m} m^{-3} O(v)\,d\nu(v)$. Along $w(t) = v + t(y - v)$, define $\tilde q(w) = \min(q(w), q(y))$; then $(q(y)^2 - q(v)^2)_+ \le q(y)^2 - \tilde q(v)^2 = \int_0^1 2 q(w) \mathbf 1_{r(w) > r(y)}\, d\, (\omega \cdot \nabla q(w))\,dt$. By Young's inequality ($\beta = 42/100$) and Jensen,
$$\frac{q(y)^4}{m^3} \le (1 + \beta)\frac{q(v)^4}{m^3} + 4\left(1 + \frac{1}{\beta}\right)\int_0^1 \mathbf 1_{r(w) > r(y)} \frac{q(w)^2 d^2}{m^3} |\omega \cdot \nabla q(w)|^2\,dt.$$
- **Sharper $C_X$ integral:** At fixed $v$ ($p = r(v) \ge m$), $d \le \ell m \le \ell p$ and 1-Lipschitzness $r(y) \ge p - d$ combined with $r(y) \le (1 + \ell) m$ give $m(y) \ge \max\big(\frac{p - d}{1 + \ell}, \frac{d}{\ell}\big)$. Integrating $3 d^2 / \max(\frac{p - d}{1 + \ell}, \frac{d}{\ell})^3$ over $[0, \ell p]$ (splitting at $x_* = \ell/(1 + 2\ell)$) yields $C_{X,\mathrm{rad}} = 3(1+\ell)^3[\frac{3}{2} + \frac{1}{2}(\frac{W_0}{1+\ell})^2 - \frac{2 W_0}{1+\ell} + \log\frac{W_0}{1+\ell}] + 3\ell^3\log W_0 \approx 5.0929$ ($W_0 = 1 + 2\ell$), so $C_X = (1 + \beta) C_{\mathrm{eff}} C_{X,\mathrm{rad}}/(\kappa_{\mathrm{lo}} u) \approx 372.72$.
- **Threefold sharper $C_E$ integral:** Changing variables $(v, y) \mapsto (w, y - v)$ at fixed $t$ ($p = r(w) = 1/q(w)$), on $\{r(w) > r(y),\, d \le \ell m\}$ we have $p > r(y) \ge m$ (so $d < \ell p$ with no $\lambda_\varepsilon$ loss) and $m \ge \max(p/W_0, d/\ell)$. Integrating $d^4 / (p^2 \max(p/W_0, d/\ell)^3)$ over $[0, \ell p]$ (angular average $1/3$ cancels the $3$ in $3 d^2\,dd$) gives $\ell^5(\frac{1}{2} - \frac{3}{10 W_0^2})$, hence $C_E = 4(1 + 1/\beta) C_{\mathrm{eff}} \ell^5(\frac{1}{2} - \frac{3}{10 W_0^2})/\kappa_{\mathrm{lo}} \approx 451.64$.

---

## 6. Thickened-quantile oscillation bound and adaptive 2D box certificate

Set $B = 1076/1000$, $B_{\mathrm{avg}} = 53/100 \le B$, and $t_0 = 127/10000$. Define $f_y(\xi) = \frac{1}{3}(1 - (r(y + R\xi)/R)^3)_+$, let $\lambda_0 = B_{\mathrm{avg}}^{-3}\mathbf 1_{|\xi| < B_{\mathrm{avg}}}\,d\nu$ be uniform probability on $B(0, B_{\mathrm{avg}})$, $\bar f_y = \int f_y\,d\lambda_0$, $f_y^* = (1 - w(y))/3$, and $d = (f_y^* - \bar f_y)_+$. When $d \le t_0$ (including $m = R$), $1 - w(y) \le 3 t_0 + 3 \bar f_y$ trivially.

For $t_0 < d \le 1/3$ and $0 < w \le 1 - 3 d$, we have the compact set $E_y \subset \overline{B(0, R_E)}$ ($R_E = \ell w^{1/3} < B$) with $\nu(E_y) \ge \varepsilon w$ on which $r(y + R\xi) \le R w^{1/3}$. Because $r$ is 1-Lipschitz, at distance $s$ from any point of $E_y$,
$$f_y^* - f_y(\xi') \le \frac{(w^{1/3} + s)^3 - w}{3} = w^{2/3} s + w^{1/3} s^2 + \frac{1}{3} s^3.$$
For any probability measure $\mu$ supported in $B(0, R_{\mathrm{supp}}) \subset B(0, B)$ with $L^2$ density, set $\sigma = \mu - \lambda_0$ and $U(\xi) = U_\sigma(\xi) + \int H_{\xi'}(\xi)\,d\mu(\xi')$ using the symmetric Neumann harmonic kernel $H_{\xi'}(\xi)$ of radius $B$. Because $\lambda_0$ is radially symmetric inside $B(0, B)$, $U_{\lambda_0}(\xi) = 1/|\xi|$ near $\partial B(0, B)$ (giving $\partial_n U = 0$ on $\partial B(0, B)$), $\int H_{\xi'}\,d\lambda_0 = H_{\xi'}(0) = 0$ by harmonic averaging, $\int U_{\lambda_0}\,d\lambda_0 = \frac{6}{5 B_{\mathrm{avg}}}$, and $U_{\lambda_0}(\xi) \ge 1/\max(B_{\mathrm{avg}}, R_{\mathrm{supp}})$ on $B(0, R_{\mathrm{supp}})$. Moreover, $H_{\xi'}(\xi) \le (\eta/(1-\eta) - \log(1-\eta))/B$ with $\eta = (R_{\mathrm{supp}}/B)^2$. Cauchy–Schwarz on $\int_{B(0, B)} \nabla U \cdot \nabla f_y\,d\nu = 3 \int f_y\,d\sigma$ yields $3(d - t_0) \le P_*\int_{|\xi|\le B} |\nabla f_y|^2\,d\nu$ provided every $(d, w)$ admits either:

1. **Thickened quantile measure $\mu = \mu_{E_y^h}$** (uniform probability on the compact set $E_y^h = E_y + \overline{B(0, h)}$, $h \ge 0$, $R_{\mathrm{supp}} = R_E + h < B$): by Brunn–Minkowski (Lieb–Loss Thm 3.2), $\nu(E_y^h)^{1/3} \ge (\varepsilon w)^{1/3} + h =: \mathrm{rad}$; by Riesz rearrangement (Lieb–Loss Thm 3.7), $\int U_\mu\,d\mu \le \frac{6}{5\,\mathrm{rad}}$; and $\int (f_y^* - f_y)\,d\mu \le w^{2/3} h + w^{1/3} h^2 + \frac{1}{3} h^3$.
2. **Pointwise smeared measure $\mu_v$** (radial density $2s\,ds/h^2$ on $B(v, h)$ around any $v \in E_y$, $R_E + h < B$): $\int U_{\mu_v}\,d\mu_v = \frac{4}{3h}$, harmonic averaging gives $\iint H_{\xi'}(\xi)\,d\mu_v\,d\mu_v = H_v(v)$ at $\eta_v = (R_E/B)^2$, and $\int (f_y^* - f_y)\,d\mu_v \le \frac{2}{3} w^{2/3} h + \frac{1}{2} w^{1/3} h^2 + \frac{2}{15} h^3$.

`certify_oscillation_Pstar()` covers the entire continuous triangle $\{t_0 \le d \le 1/3,\, 0 \le w \le 1 - 3 d\}$ by exact rational rectangles $[d_l, d_h] \times [w_l, w_h]$ with adaptive subdivision (maximum depth 6), certifying $P_* \le 910$ everywhere and hence $F_0 = \frac{11}{8} B^3 P_* \approx 1{,}558.70$. Ray integration of $3 \bar f_y$ on $B(0, B_{\mathrm{avg}})$ contributes $3 B_{\mathrm{avg}}\sqrt{11/40}\sqrt{A E} = \sqrt{\frac{99}{40} B_{\mathrm{avg}}^2}\sqrt{A E}$ to $B_{0,V}$.

---

## 7. Final upper-endpoint assembly

Splitting $B_{0,V}\sqrt{A \cdot \frac{9}{4} z^2 V(u)} + B_{0,J}\sqrt{A J} \le (\tau_V + \tau_J) A + \frac{B_{0,V}^2}{4\tau_V}\cdot\frac{9}{4} z^2 V(u) + \frac{B_{0,J}^2}{4\tau_J} J$ with $\tau_V = 86/10000$, $\tau_J = 20/10000$ ($B_{0,V} \approx 4.2331$, $B_{0,J} \approx 22.2189$), we obtain $p = 1 - 3 t_0 - (\kappa_{\mathrm{lo}} u)^{-1} - (\tau_V + \tau_J) \approx 0.060931 > 0$ and
$$\frac{p I}{z^4} \le H_V V(u) + H_J J + H_L L,$$
with $H_V = (F_0 + C_E + B_{0,V}^2/(4\tau_V))\frac{9}{4} z^2 \approx 5{,}634.0$, $H_J = 154 p/z^4 + C_X x_J + B_{0,J}^2/(4\tau_J) \approx 175{,}638$, and $H_L = C_X x_L \approx 19{,}880{,}728$. In Branch 2, shifting the small surplus $(\lambda_J - x_{\mathrm{opt}}) J \ge \frac{3}{8} M(z)(\lambda_J - x_{\mathrm{opt}}) V(u)$ ($x_{\mathrm{opt}} \approx 0.008770 \le \lambda_J = 0.009$, $\mathrm{eff}\,\lambda_V \approx 2.8132 \times 10^{-4}$) balances all three competing denominators at $\approx 20{,}027{,}013$:
$$\delta = \frac{p / z^4}{\max\big(H_V / \mathrm{eff}\,\lambda_V,\; H_J / x_{\mathrm{opt}},\; H_L\big)} \approx 3.1090685 \times 10^{-9} < \frac{1}{50}\cdot 10^{-6}.$$
Hence $J - \frac{3}{8}\operatorname{Var}_f(Z) + L \ge \delta I$ in both branches, and Theorem S17 of Pálsson's supplement gives $C_{\mathrm{LO}} \le (\frac{9}{10} - \delta)(4\pi/3)^{1/3}$. Using the exact integer Machin upper bound on $\pi$ at scale $2^{960}$ and exact integer cubing (`icbrt_floor` + 1), `run.py` rounds upward to 30 decimal places: `1.450792753603029222288449674732`.

---

## 8. Independent 230-digit BCC lower bound (Laplace S-fraction + binary-halving exponentials)

For the floating BCC crystal trial states of Lewin–Lieb–Seiringer (2019), Ewald/Poisson splitting at $t = 1/4$ gives $C_{\mathrm{LO}} \ge C_{\mathrm{BCC}} = 4^{1/3}(1 - \Sigma/2)$ where
$$\Sigma = \sum_{q \ge 1} D_q \left(q^{-1/2} - \int_0^1 e^{-\pi q s^2/4}\,ds\right) + \sum_{d \ge 1} F_d \frac{e^{-\pi d}}{\pi d},$$
with $D_q$ counting nonzero same-parity integer triples of squared norm $q$ and $F_d$ counting nonzero even-sum integer triples of squared norm $d$.

`compute_bcc_lower_bound()` evaluates $\Sigma$ in pure exact integer arithmetic at scale $2^{960}$ (all divisions rounded outward):
- **Shell verification (`bcc_shells_verified`):** Enumerates all direct shells $q \le K_{\mathrm{dir}} = 820$ (276 occupied shells, 24,692 vectors) and dual shells $d \le K_{\mathrm{dual}} = 210$ (98 occupied shells, 6,458 vectors) and cross-checks every shell multiplicity against 1D even/odd theta-series integer convolutions (`ev^3 + od^3` and `ev^3 + 3 ev od^2`).
- **Cancellation-free evaluation:** For $y = \pi q/4 \le 32$, the direct term uses `math.isqrt` plus alternating Taylor series of $\int_0^1 e^{-y s^2}\,ds$. For $y > 32$, we rewrite $q^{-1/2} - \int_0^1 e^{-y s^2}\,ds = \frac{e^{-y}}{2y} I(y)$ where $I(y) = \int_0^\infty e^{-u}(1 + u/y)^{-1/2}\,du$ admits Laplace's positive S-fraction $I(y) = \cfrac{1}{1 + \cfrac{1/(2y)}{1 + \cfrac{2/(2y)}{1 + \dots}}}$. Since every partial numerator is positive, the depth-$M$ remainder lies strictly in $[0, M/(2y)]$, which is propagated backward in outward-rounded integer intervals; $e^{-y}$ is evaluated without cancellation by binary argument halving ($y/2^k \le 1/4$), alternating Taylor, and $k$ interval squarings.
- **Tail and cube-root certification:** Using $\exp(3/4) > 2$ (checked via `exp_lo`) and multiplicity $\le 27 q^2$, the omitted tail is bounded by exact geometric sums for $q > 820$ ($r = 1/2$) and $d > 210$ ($r = 1/16$). Exact integer cubing checks $(r_{\mathrm{lo}}^3)(2 \cdot 2^{3\cdot 960}) \le 10^{690} u_{\mathrm{lo}}^3 \le 10^{690} u_{\mathrm{hi}}^3 < (r_{\mathrm{lo}} + 1)^3(2 \cdot 2^{3\cdot 960})$, certifying all 230 decimal digits of the reported lower endpoint. An offline cross-check at a second Ewald splitting point ($t_0 = 1/9$) agreed on all 200 tested digits.

---

## Verification

- **Format check:** `python3 -I tools/physics_evidence_check.py --author V16-git --problem lieb-oxford-inequality-optimal-constant evidence/physics/lieb-oxford-inequality-optimal-constant/V16-git-1/*`
- **Isolated execution & exact rational claim comparison:** `python3 -I evidence/physics/lieb-oxford-inequality-optimal-constant/V16-git-1/run.py > out.txt` (completes in ~11.4 s on 1 core, pure stdlib `int`/`Fraction`, zero floats) followed by `python3 -I tools/physics_claim.py claim.json out.txt`.
