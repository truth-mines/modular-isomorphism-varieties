# General-field resolution of García-Lucas–Margolis Problem 5.6 and characteristic-2 parity classification (Lean 4)

This repository contains a standalone Lean 4.35.0 proof resolving Problem 5.6 of Diego García-Lucas and Leo Margolis (*Forum Mathematicum* 36(5), 1321-1340, 2024; [`arXiv:2306.06957`](https://arxiv.org/abs/2306.06957)) and establishing the complete $\mathrm{GL}_{2r}(F)$ parity classification of the characteristic-2 varieties $V_F(g_{r,k}, h_r)$ studied by Chih-Chiang Kao and Wei-Liang Sun ([`arXiv:2611.38589`](https://arxiv.org/abs/2611.38589), November 2026). Every theorem holds over every field $F$ of characteristic $2$ (finite, infinite, algebraic, transcendental, or imperfect) and every integer $r \ge 1$.

Lean 4 verifies all seven compared theorems without `sorry`, without `native_decide`, and using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical context

For a field $F$ of characteristic $2$, an integer $r \ge 1$, and an integer $k$ with $0 \le k \le r$, define the quadratic and cubic forms on $F^{2r}$ with coordinates $(x_1, y_1, \dots, x_r, y_r)$ by:

$$f_r(x) = \sum_{i=1}^r x_i y_i, \qquad g_{r,k}(x) = \sum_{i=1}^k (x_i^2 + y_i^2) + f_r(x), \qquad g_r(x) = g_{r,1}(x), \qquad h_r(x) = \sum_{i=1}^r x_i y_i (x_i + y_i).$$

Write $V_F(q, h_r) = \{x \in F^{2r} \mid q(x) = 0 \text{ and } h_r(x) = 0\}$.

- **García-Lucas and Margolis (2024)** ([*Forum Mathematicum* 36(5), 1321-1340](https://doi.org/10.1515/forum-2023-0237); [`arXiv:2306.06957`](https://arxiv.org/abs/2306.06957)) reduced the Modular Isomorphism Problem for a family of nilpotency class-2 $2$-groups with cyclic center to the $\mathrm{GL}_{2r}(F)$-equivalence of $V_F(f_r, h_r)$ and $V_F(g_r, h_r)$, and asked in Problem 5.6 whether these varieties are linearly non-equivalent over every field $F$ of characteristic $2$ containing a root of $\omega^2 + \omega + 1 = 0$ for all $r \ge 2$.
- **Kao and Sun (November 2026)** ([`arXiv:2611.38589`](https://arxiv.org/abs/2611.38589)) proved the finite-field case (Theorem A) using character-sum point counts for $|V_{\mathbb{F}_q}(g_{r,k}, h_r)|$, which suffices for the Modular Isomorphism Problem via finite-field reduction, and gave an explicit linear involution (Remark 4.3) exchanging $V_F(g_{r,k}, h_r)$ and $V_F(g_{r,k+2}, h_r)$.
- **Margolis (2022)** ([*Jahresbericht der Deutschen Mathematiker-Vereinigung*](https://doi.org/10.1365/s13291-022-00249-5)) surveys the Modular Isomorphism Problem.

This formalization resolves Problem 5.6 and the full $\mathrm{GL}_{2r}(F)$ parity classification over arbitrary fields $F$ of characteristic $2$ and all $r \ge 1$ using elementary linear algebra, Frobenius descent to $\mathbb{F}_2$, and exact zero counts over $\mathbb{F}_2$.

## Compared theorems

`comparator.json` verifies seven public theorems in `Challenge.lean` against `Solution.lean`.

1. `ModularIsomorphismVarieties.no_halfDim_subspace_in_elliptic_variety`. Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalElliptic` contains no `r`-dimensional `F`-linear subspace.
2. `ModularIsomorphismVarieties.no_linearEquiv_modularIsomorphism_varieties`. Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent.
3. `ModularIsomorphismVarieties.garciaLucas_margolis_problem_five_six`. Resolves Problem 5.6 of García-Lucas and Margolis (`arXiv:2306.06957`) for every field `F` of characteristic `2` containing a root of `ω ^ 2 + ω + 1 = 0` and every `r ≥ 2`.
4. `ModularIsomorphismVarieties.linearEquiv_shiftedVarieties_iff_parity`. Proves that for every field `F` of characteristic `2`, every `1 ≤ r`, and all `kLeft, kRight ≤ r`, `commonZeros (evalShifted kLeft)` and `commonZeros (evalShifted kRight)` are `GL_{2r}(F)`-equivalent if and only if `kLeft % 2 = kRight % 2`.
5. `ModularIsomorphismVarieties.garciaLucasMargolisProblemFiveSix_proved`. Wrapper proving `GarciaLucasMargolisProblemFiveSix`.
6. `ModularIsomorphismVarieties.charTwoModularIsomorphismVarietiesNonEquivalent_proved`. Wrapper proving `CharTwoModularIsomorphismVarietiesNonEquivalent`.
7. `ModularIsomorphismVarieties.charTwoShiftedVarietiesParityClassification_proved`. Wrapper proving `CharTwoShiftedVarietiesParityClassification`.

## Repository layout

| File | Role |
|---|---|
| `Challenge.lean` | Minimal Mathlib-only definitions and `sorry`-stubbed statements of the 7 compared theorems |
| `ModularIsomorphismVarieties/ChallengeDefs.lean` | Byte-identical core definitions shared with `Solution` (zero `sorry`) |
| `ModularIsomorphismVarieties/Defs.lean` | Paired coordinate space `PairVec F r`, `coordEquiv`, transport lemmas, and Kao and Sun's characteristic-2 linear involution `parityStepEquiv` (`exists_linearEquiv_of_parity_eq`) |
| `ModularIsomorphismVarieties/FrobeniusDescent.lean` | Polarization of `shiftedQuad` and `cubicForm`, nondegeneracy of `sympForm`, closure under `coordSq`, pivot basis selection, descent to `ZMod 2`, exact `ZMod 2` zero counts, and `no_linearEquiv_hyperbolic_elliptic` |
| `ModularIsomorphismVarieties/MainTheorems.lean` | Exports all 7 compared theorems directly on `Fin (2 * r) → F` |
| `Solution.lean` | Entry module re-exporting `ModularIsomorphismVarieties` |
| `PROOF.md` | Mathematical proof overview linked to Lean declarations |

## Verification

Build the challenge and solution targets and run Palomar Comparator (Lean `v4.35.0`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For multi-kernel verification (Lean's kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), run:

```bash
lake comparator --paranoid --config comparator.json
```

If `bubblewrap` user namespaces are unavailable in your environment, pass `--inadvisably-no-sandbox`.

## License

MIT. See [`LICENSE`](LICENSE).
