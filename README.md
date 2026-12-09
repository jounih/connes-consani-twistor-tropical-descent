# Fermionic Spin-Bundle Obstructions on the Absolute Twistor Line and $p$-Perfected Tropical Descent of Frobenius Eigenspaces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24992553.svg)](https://doi.org/10.5281/zenodo.24992553)

**Author:** Jouni Helminen (`jouni@helminen.co`)  
**Preprint PDF (17 pages):** [`main.pdf`](main.pdf)  
**Zenodo Archive (v1.0.0):** [10.5281/zenodo.24992553](https://zenodo.org/records/24992553) (Concept DOI: `10.5281/zenodo.24992552`)

## Summary

This repository contains the standalone pure-mathematics manuscript, zero-Mathlib Lean 4.36.0 formalization, and deterministic verification suite investigating structural questions from Alain Connes and Caterina Consani's 2026 preprints `arXiv:2606.06604` (*On the Absolute Geometry of $\operatorname{Spec}\mathbf{Z}$ and the Fargues–Fontaine curve*) and `arXiv:2609.00299` (*The Absolute Twistor Line and the Geometry of $\overline{\operatorname{Spec}\mathbb{Z}}$*):

1. **Polar–Equatorial Lefschetz Splitting & Gaussian Dedekind Zeta Function (Theorem 1):** On the archimedean twistor line $C_\infty(\mathbb{C}) \cong \mathbb{P}^1(\mathbb{C})$ under the odd-Frobenius dynamical system $\mathrm{Fr}_n$ ($n \in \mathbb{N}_{\mathrm{odd}}^\times$), the $p^k + 1$ simple fixed points of $\mathrm{Fr}_p^k$ split canonically into $1 + \chi_{-4}(p)^k$ polar fixed points and $p^k - \chi_{-4}(p)^k$ equatorial fixed points. The polar Artin–Mazur dynamical zeta functions reproduce the exact odd-prime Euler factors of $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$, while the equatorial factor cancels the $\chi_{-4}$-twist to recover $Z(\mathbb{P}^1_{\mathbb{F}_p}, T)$.
2. **Bosonic–Fermionic $\mathbb{Z}_2$ Spin-Bundle Obstruction & Weyl Traces (Theorem 2):** Lifting $\mathrm{Fr}_n$ to homogeneous $2$-spinors and the line bundles $\mathcal{O}(k)$ ($k = 2j$) yields a strict graded semigroup action for bosonic (even) $k$ and a nontrivial $\mathbb{Z}_2$ cocycle $c(m,n)^k = (-1)^k$ on $m \equiv n \equiv 3 \pmod 4$ for fermionic (odd) $k$. No scalar rescaling factoring modulo any finite integer $M \ge 1$ over any commutative ring in which $2$ is not a zero-divisor (in particular $\mathbb{C}^\times$) can untwist this cocycle; the unique strict prime-generated resolution on $\mathbb{N}_{\mathrm{odd}}^\times$ is the non-congruence sign $\eta(n) = (-1)^{\lfloor s(n)/2 \rfloor}$. The Weyl pole-swap trace on $H^0(\mathbb{P}^1, \mathcal{O}(1))$ coincides identically with $1 + \chi_{-4}(p)$.
3. **Sharp Tropical Obstruction on $\mathcal{O}_{\mathcal{S}}$ & $p$-Perfected Descent of $B^{\varphi = p^r}$ to $C_p$ (Theorem 3):** Addressing the open question in Section 5 of `arXiv:2606.06604`, convexity alone proves $B^{\varphi = p^r} = 0$ for $r < 0$, while no non-constant integer-slope convex section of the unperfected scaling-site sheaf $\mathcal{O}_{\mathcal{S}}$ can realize $B^{\varphi = p^r}$ for any $r \ge 1$. Localizing to the $p$-perfected tropical sheaf $\mathcal{O}_{\mathcal{S},p}$ (slope group $H_p = \mathbb{Z}[1/p]$) resolves the obstruction completely: Fontaine's period $t = \log([\varepsilon]) \in B^{\varphi = p}$ tropicalizes explicitly to $\tau(t)(u) = \sup_{j \in \mathbb{Z}} (j - p^j u)$ and descends to a distributional Green's function for a degree-$1$ divisor on $C_p = \mathbb{R}_+^\times / p^{\mathbb{Z}}$.
4. **Standalone Lean 4.36.0 Certification (Theorem 4):** All 18 core algebraic, dynamical, cocycle, Weyl-trace, and tropical theorems are machine-checked without Mathlib in [`ConnesConsaniTwistorTropical.lean`](ConnesConsaniTwistorTropical.lean) (zero `sorry`, zero custom axioms, zero `Lean.ofReduceBool`, independently replayed with `leanchecker --fresh`).

## Contents

- `main.pdf` — Compiled 17-page AMS-style preprint.
- `main.tex` — Complete LaTeX source (self-contained bibliography).
- `ConnesConsaniTwistorTropical.lean` — Standalone zero-Mathlib Lean 4.36.0 proof module (915 lines, 18 theorems).
- `lean-toolchain` — Exact Lean toolchain pin (`leanprover/lean4:v4.36.0`).
- `verify_paper.py` — Deterministic algebraic and numerical verification script across all four mathematical pillars.
- `test_verify_paper.py` — Strict `pytest` suite covering all four pillars plus live Lean 4.36.0 compilation and `leanchecker --fresh` replay.
- `LICENSE` — MIT License for code and formalization files.

## Reproducibility

### 1. Lean 4.36.0 Compilation & Independent Kernel Replay

```bash
lean -DwarningAsError=true -o /tmp/ConnesConsaniTwistorTropical.olean ConnesConsaniTwistorTropical.lean
LEAN_PATH=/tmp leanchecker --fresh ConnesConsaniTwistorTropical
```

### 2. Deterministic Verification & Full Test Suite

Requires Python 3.10+, `numpy`, and `pytest` (plus Lean 4.36.0 for the live kernel replay test):

```bash
python3 -B -W error verify_paper.py
python3 -B -W error -m pytest -v test_verify_paper.py
```

### 3. Rebuild the PDF from Source

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## License

The manuscript (`main.tex`, `main.pdf`) is distributed under **CC-BY-4.0** (matching the Zenodo record). Code, verification scripts, and the Lean 4 formalization are released under the [MIT License](LICENSE).
