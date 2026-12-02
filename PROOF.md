# Proof overview for modular isomorphism varieties in characteristic two

This document summarizes the mathematical proof formalized in `ModularIsomorphismVarieties/*.lean` and maps each step to its Lean declarations.

## 1. Coordinate spaces and Kao–Sun parity involution (`ChallengeDefs.lean`, `Defs.lean`)

The challenge theorems are stated directly on `Fin (2 * r) → F` using `evalHyperbolic`, `evalShifted`, `evalElliptic`, `evalCubic`, and `commonZeros`. Inside `Defs.lean`, `coordEquiv F r : (Fin (2 * r) → F) ≃ₗ[F] PairVec F r` identifies `Fin (2 * r) → F` with `PairVec F r := (Fin r ⊕ Fin r) → F` by interleaving even and odd slots (`coordIndexEquiv`), sending `commonZeros (evalShifted k)` onto `variety (shiftedQuad k)` (`coordEquiv_image_commonZeros_evalShifted`).

Over any commutative ring `F` of characteristic `2` and any `k` with `k + 2 ≤ r`, Kao and Sun's linear involution `parityStepEquiv hk` adds the four-coordinate sum `parityPairSum hk v` of blocks `k` and `k + 1` to every coordinate in those two blocks. Direct algebraic identities in characteristic `2` (`charTwo_quad_pair_identity`, `charTwo_cubic_pair_identity`) show:

- `shiftedQuad k (parityStepEquiv hk v) = shiftedQuad (k + 2) v` (`shiftedQuad_parityStepEquiv`);
- `cubicForm (parityStepEquiv hk v) = cubicForm v` (`cubicForm_parityStepEquiv`).

Iterating `parityStepEquiv` proves that `variety (shiftedQuad kLeft)` and `variety (shiftedQuad kRight)` are linearly equivalent over every characteristic-2 commutative ring whenever `kLeft % 2 = kRight % 2` (`exists_linearEquiv_of_parity_eq`).

## 2. Polarization and coordinatewise squaring invariance (`FrobeniusDescent.lean`)

Let $F$ be any field of characteristic $2$, $r \ge 1$, and $L \subseteq \text{PairVec } F\ r$ an $r$-dimensional $F$-linear subspace contained in `variety (shiftedQuad k)`.

1. **Symplectic Lagrangian property.** Expanding `shiftedQuad k (u + v)` in characteristic $2$ cancels cross terms in the squared coordinates and gives `shiftedQuad k (u + v) = shiftedQuad k u + shiftedQuad k v + sympForm u v` (`shiftedQuad_add`). Since `shiftedQuad k` vanishes on $L$, `sympForm u v = 0` for all $u, v \in L$. The restriction map `sympRestrict L : PairVec F r →ₗ[F] Module.Dual F L` is surjective (`sympRestrict_surjective`), so `Module.finrank F (sympOrth L) + Module.finrank F L = 2 * r` (`finrank_sympOrth_add`), forcing `sympOrth L = L` (`sympOrth_eq_self_of_isotropic`).
2. **Closure under `coordSq`.** Expanding `cubicForm (u + t • v)` in characteristic $2$ yields

   $$h_r(u + t v) = h_r(u) + t\,\omega(u^{(2)}, v) + t^2\,\omega(v^{(2)}, u) + t^3\,h_r(v)$$

   (`cubicForm_add_smul`), where `coordSq u` squares each coordinate and $\omega$ is `sympForm`. For $u, v \in L$, both $h_r(u)$ and $h_r(v)$ vanish. If $F$ has an element $t \notin \{0, 1\}$, comparing $t = 1$ with $t$ eliminates $\omega(v^{(2)}, u)$ and gives $t(t + 1)\,\omega(u^{(2)}, v) = 0$, hence `coordSq u ∈ sympOrth L = L`. If $F = \mathbb{F}_2$, then `coordSq u = u ∈ L` directly (`coordSq_mem_of_isotropic`).

## 3. Pivot basis and Frobenius descent to `ZMod 2` (`FrobeniusDescent.lean`)

1. **Pivot projection (`exists_pivot_proj_bijective`).** The coordinate evaluation functionals span `Module.Dual F L`. Extracting a linearly independent spanning subset `J : Finset (Fin r ⊕ Fin r)` of cardinality $r = \dim_F L$ yields a bijective coordinate projection `projEquiv : L ≃ₗ[F] (J → F)`.
2. **Idempotent basis (`exists_zmodTwo_isotropic_subspace`).** Let `basisVec j := projEquiv.symm (Pi.single j 1)` for `j ∈ J`. On the pivot coordinates `J`, `coordSq (basisVec j)` agrees with `basisVec j` because `0^2 = 0` and `1^2 = 1`. Since `coordSq (basisVec j) ∈ L` and `projEquiv` is injective, `coordSq (basisVec j) = basisVec j` on all coordinates, so every entry lies in `{0, 1}`. Pulling back these `{0, 1}`-valued vectors along the injective ring homomorphism `ZMod.castHom (dvd_refl 2) F : ZMod 2 →+* F` yields $r$ linearly independent vectors over `ZMod 2` spanning an $r$-dimensional subspace `subBase` on which `shiftedQuad k` vanishes.

## 4. Exact zero counts over `ZMod 2` and separation (`FrobeniusDescent.lean`, `MainTheorems.lean`)

Two exact cardinality counts over `ZMod 2` contradict one another for `k = 1`:

- **Direct induction for `shiftedQuad 1` (`card_zmodTwo_ellipticQuad_zero`).** Splitting off the last coordinate pair `(x_r, y_r)` via `splitLastEquiv` writes `shiftedQuad 1` on $r + 1$ pairs as `shiftedQuad 1 w + a * b`. Counting zeros across $(a, b) \in \mathbb{F}_2^2$ gives the recurrence and closed form $2^{2r - 1} - 2^{r - 1}$ for every $r \ge 1$.
- **Lagrangian count for any `shiftedQuad k` with an $r$-dimensional isotropic subspace (`card_zmodTwo_shiftedQuad_zero_of_isotropic`).** Choosing a complement `subComp` to `subBase` splits `PairVec (ZMod 2) r` as `subComp × subBase`. For $w = 0$, all $2^r$ vectors in `subBase` satisfy `shiftedQuad k (w + u) = 0`. For each of the $2^r - 1$ nonzero $w \in \text{subComp}$, `w ∉ sympOrth subBase = subBase`, so `u ↦ sympForm w u` is a nonzero linear functional on `subBase` whose fiber has cardinality $2^{r - 1}$ (`card_zmodTwo_linear_fiber`). Summing gives $2^r + (2^r - 1) 2^{r - 1} = 2^{2r - 1} + 2^{r - 1}$.

Since $2^{r - 1} \ge 1$ for $r \ge 1$, `variety (shiftedQuad 1)` contains no $r$-dimensional $F$-linear subspace (`not_exists_isotropic_subspace_ellipticQuad`, `no_halfDim_subspace_in_elliptic_variety`). By contrast, `hyperbolicSubspace F r = {v | ∀ i, v (Sum.inl i) = 0}` is an $r$-dimensional subspace inside `variety (shiftedQuad 0)` (`finrank_hyperbolicSubspace`, `hyperbolicSubspace_subset_variety`). Since any linear equivalence preserves $r$-dimensional subspaces, `variety (shiftedQuad 0)` and `variety (shiftedQuad 1)` are not linearly equivalent (`no_linearEquiv_hyperbolic_elliptic`, `no_linearEquiv_modularIsomorphism_varieties`, `garciaLucas_margolis_problem_five_six`). Combining this obstruction with `exists_linearEquiv_of_parity_eq` proves the complete $\mathrm{GL}_{2r}(F)$ parity classification (`linearEquiv_shiftedVarieties_iff_parity`).
