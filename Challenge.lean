module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Modular Isomorphism Varieties in Characteristic Two: General-Field Proof of Problem 5.6 and Parity Classification

García-Lucas and Margolis (*Forum Mathematicum* 36(5), 1321-1340, 2024; `arXiv:2306.06957`,
Problem 5.6) asked whether the characteristic-2 varieties `V_F(f_r, h_r)` and `V_F(g_r, h_r)` are
linearly non-equivalent over every field `F` of characteristic `2` containing a primitive cube root
of unity for all `r ≥ 2`. Kao and Sun (`arXiv:2611.38589`, November 2026) resolved the finite-field
case via character-sum point counts and gave an explicit characteristic-2 involution relating
`g_{r,k}` and `g_{r,k+2}`.

This challenge states seven theorems resolving Problem 5.6 and the complete `GL_{2r}(F)` parity
classification over every field `F` of characteristic `2` and every `r ≥ 1`:

1. `ModularIsomorphismVarieties.no_halfDim_subspace_in_elliptic_variety`
2. `ModularIsomorphismVarieties.no_linearEquiv_modularIsomorphism_varieties`
3. `ModularIsomorphismVarieties.garciaLucas_margolis_problem_five_six`
4. `ModularIsomorphismVarieties.linearEquiv_shiftedVarieties_iff_parity`
5. `ModularIsomorphismVarieties.garciaLucasMargolisProblemFiveSix_proved`
6. `ModularIsomorphismVarieties.charTwoModularIsomorphismVarietiesNonEquivalent_proved`
7. `ModularIsomorphismVarieties.charTwoShiftedVarietiesParityClassification_proved`
-/

set_option autoImplicit false

@[expose] public section

namespace ModularIsomorphismVarieties

open scoped BigOperators

/-- Hyperbolic quadratic form `f_r = ∑ i, x_i * y_i` directly on `Fin (2 * r) → F`. -/
def evalHyperbolic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r,
    x ⟨2 * i.val, Nat.mul_lt_mul_of_pos_left i.isLt Nat.zero_lt_two⟩ *
      x ⟨2 * i.val + 1, Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i.val).symm) (Nat.mul_le_mul_left 2 i.isLt)⟩

/-- `k`-shifted quadratic form `g_{r,k} = ∑_{i < k} (x_i^2 + y_i^2) + ∑_i x_i y_i` directly on
`Fin (2 * r) → F`. -/
def evalShifted {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) (x : Fin (2 * r) → F) : F :=
  (∑ i : Fin r,
    if i.val < k then
      (x ⟨2 * i.val, Nat.mul_lt_mul_of_pos_left i.isLt Nat.zero_lt_two⟩) ^ 2 +
        (x ⟨2 * i.val + 1, Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i.val).symm) (Nat.mul_le_mul_left 2 i.isLt)⟩) ^ 2
    else 0) +
    evalHyperbolic x

/-- Elliptic quadratic form `g_r = g_{r,1}` directly on `Fin (2 * r) → F`. -/
def evalElliptic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  evalShifted 1 x

/-- Cubic form `h_r = ∑ i, x_i * y_i * (x_i + y_i)` directly on `Fin (2 * r) → F`. -/
def evalCubic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r,
    x ⟨2 * i.val, Nat.mul_lt_mul_of_pos_left i.isLt Nat.zero_lt_two⟩ *
      x ⟨2 * i.val + 1, Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i.val).symm) (Nat.mul_le_mul_left 2 i.isLt)⟩ *
      (x ⟨2 * i.val, Nat.mul_lt_mul_of_pos_left i.isLt Nat.zero_lt_two⟩ +
        x ⟨2 * i.val + 1, Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i.val).symm) (Nat.mul_le_mul_left 2 i.isLt)⟩)

/-- Common zero locus `{x | q x = 0 ∧ evalCubic x = 0}` in `Fin (2 * r) → F`. -/
def commonZeros {F : Type*} [Semiring F] {r : ℕ}
    (q : (Fin (2 * r) → F) → F) : Set (Fin (2 * r) → F) :=
  {x | q x = 0 ∧ evalCubic x = 0}

/-- García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6): for every field `F` of
characteristic `2` containing a root of `ω ^ 2 + ω + 1 = 0` and every `r ≥ 2`, the varieties
`commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent. -/
def GarciaLucasMargolisProblemFiveSix : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 2 ≤ r → (∃ ω : F, ω ^ 2 + ω + 1 = 0) →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Over every field `F` of characteristic `2` (finite, infinite, algebraic, transcendental, or
imperfect) and every `r ≥ 1`, `commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not
`GL_{2r}(F)`-equivalent. -/
def CharTwoModularIsomorphismVarietiesNonEquivalent : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r : ℕ), 1 ≤ r →
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r))

/-- Complete `GL_{2r}(F)` parity classification of Kao and Sun's characteristic-2 varieties
`V_F(g_{r,k}, h_r)`: for every field `F` of characteristic `2`, every `1 ≤ r`, and all
`kLeft, kRight ≤ r`, linear equivalence holds iff `kLeft % 2 = kRight % 2`. -/
def CharTwoShiftedVarietiesParityClassification : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (r kLeft kRight : ℕ),
    1 ≤ r → kLeft ≤ r → kRight ≤ r →
      ((∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
        φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
        kLeft % 2 = kRight % 2)

section HeadlineTheorems

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, `commonZeros evalElliptic`
contains no `r`-dimensional `F`-linear subspace. -/
theorem no_halfDim_subspace_in_elliptic_variety {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ L : Submodule F (Fin (2 * r) → F),
      Module.finrank F L = r ∧ ∀ x ∈ L, x ∈ commonZeros (evalElliptic (F := F) (r := r)) := by
  sorry

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, the varieties
`commonZeros evalHyperbolic` and `commonZeros evalElliptic` are not `GL_{2r}(F)`-equivalent. -/
theorem no_linearEquiv_modularIsomorphism_varieties {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r)) := by
  sorry

/-- Resolution of García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6): for every field
`F` of characteristic `2` containing a root of `ω ^ 2 + ω + 1 = 0` and every `r ≥ 2`, the
varieties `V_F(f_r, h_r)` and `V_F(g_r, h_r)` are not `GL_{2r}(F)`-equivalent. -/
theorem garciaLucas_margolis_problem_five_six {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 2 ≤ r) (_hCube : ∃ ω : F, ω ^ 2 + ω + 1 = 0) :
    ¬ ∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalHyperbolic (F := F) (r := r)) =
        commonZeros (evalElliptic (F := F) (r := r)) := by
  sorry

/-- Complete `GL_{2r}(F)` parity classification of Kao and Sun's characteristic-2 varieties
`V_F(g_{r,k}, h_r)`: over every field `F` of characteristic `2` and for all `1 ≤ r` and
`kLeft, kRight ≤ r`, `commonZeros (evalShifted kLeft)` and `commonZeros (evalShifted kRight)` are
linearly equivalent if and only if `kLeft % 2 = kRight % 2`. -/
theorem linearEquiv_shiftedVarieties_iff_parity {F : Type*} [Field F] [CharP F 2]
    {r kLeft kRight : ℕ} (hr : 1 ≤ r) (hLeft : kLeft ≤ r) (hRight : kRight ≤ r) :
    (∃ φ : (Fin (2 * r) → F) ≃ₗ[F] (Fin (2 * r) → F),
      φ '' commonZeros (evalShifted kLeft) = commonZeros (evalShifted kRight)) ↔
      kLeft % 2 = kRight % 2 := by
  sorry

/-- Proof of `GarciaLucasMargolisProblemFiveSix`. -/
theorem garciaLucasMargolisProblemFiveSix_proved : GarciaLucasMargolisProblemFiveSix := by
  sorry

/-- Proof of `CharTwoModularIsomorphismVarietiesNonEquivalent`. -/
theorem charTwoModularIsomorphismVarietiesNonEquivalent_proved :
    CharTwoModularIsomorphismVarietiesNonEquivalent := by
  sorry

/-- Proof of `CharTwoShiftedVarietiesParityClassification`. -/
theorem charTwoShiftedVarietiesParityClassification_proved :
    CharTwoShiftedVarietiesParityClassification := by
  sorry

end HeadlineTheorems

end ModularIsomorphismVarieties
