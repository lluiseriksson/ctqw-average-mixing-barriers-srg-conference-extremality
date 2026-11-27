# Universal Average-Mixing Barriers, Conference-Graph Extremality, and Exact Diophantine Uniformization for Continuous-Time Quantum Walks on Strongly Regular Graphs

**Author:** Lluis Eriksson  
**Date:** November 27, 2026  
**Licenses:** MIT (code, Lean 4 proofs, tests, certificates) / CC-BY-4.0 (manuscript and figures)  
**Governance:** AIRR-FOUNDER-1.0 (prepared with Google Antigravity assistance)

## Main Results

1. **Theorem 1 (Universal Cesàro Return Barrier, Conference Extremality & Complement Sign-Flip):**
   For every primitive $\mathrm{SRG}(n, k, \lambda, \mu)$, $\widehat{M} = \sum_\theta E_\theta^{\circ 2}$ is strictly rational and obeys $\widehat{M}_{uu} = \frac{1 + m_r^2 + m_s^2}{n^2} \ge \frac{n^2 - 2n + 3}{2n^2} > \frac{1}{n}$ ($\forall n \ge 4$), with equality **iff** $G$ is a conference graph. Moreover, $\widehat{M}_{\mathrm{adj}} - \widehat{M}_{\mathrm{nonadj}} = \frac{2(n - 2k + \lambda - \mu)}{n\Delta}$, which negates under complementation and vanishes iff the Seidel eigenvalue $\theta_0$ equals $(\theta_r + \theta_s)/2$.
2. **Theorem 2 (Infinite Non-Conference Off-Diagonal Uniform SRG Family & $n \le 1200$ Classification):**
   Introduces the infinite polynomial parameter family $n(t) = (t+1)(4t+1)^2$, $k(t) = t(2t+1)(4t+3)$, $\mu(t) = 2t(t+1)(2t+1)$, $r = t$, $s = -(2t+1)^2$, $m_s = t(4t+3)$ achieving exact off-diagonal Cesàro uniformity. Both Krein conditions hold for all $t \ge 1$, while the absolute bound fails uniquely at $t = 1$ ($50 > 35$) and holds for all $t \ge 2$ (realized at $t = 2$ by the Ternary Golay dual coset graph $\mathrm{SRG}(243, 110, 37, 60)$). Exhaustive zero-float scan over $n \le 1200$ confirms only $n \in \{243, 676\}$ survive Krein + absolute bounds.
3. **Theorem 3 (Moment-Line Polytope Dichotomy, Universal $t$-Family UAM No-Go & Exact 16-Vertex IUM):**
   Proves unconditionally that every member $t \ge 1$ of the off-diagonal Cesàro-uniform family obeys $\max_{c_3 \in [-1,1]} c_1(c_3) = -\frac{16t^3 + 8t^2 + t - 1}{2} \le -12 < -1$, ruling out UAM under every time distribution (separating off-diagonal Cesàro uniformity from UAM). Certifies empty-polytope UAM no-go on Schläfli and Higman–Sims, exact $16 \times 16$ Hadamard-involution IUM at $t = \pi/4$ on Clebsch, $L_2(4)$, and Shrikhande, and a 16-graph zero-float SRG mixing atlas.

## Two-Layer Verification & Reproduction

- **Layer 1 (Lean 4.36.0):** 20 constructive, axiom-free theorems (`0 sorry`, `0 Classical.choice`, `-DwarningAsError=true`) in `lean/CtqwSrgAverageMixing.lean`.
- **Layer 2 (Zero-Float Python):** 16 SHA-256 certificates under `certificates/MANIFEST.json` + 56 adversarial tests in `tests/test_adversarial.py`.

```bash
lean -DwarningAsError=true lean/CtqwSrgAverageMixing.lean
python verification/verify_ctqw_srg_mixing.py
pytest -q
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
