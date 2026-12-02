module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared Core Definitions for Modular Isomorphism Varieties in Characteristic Two

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean` and
`MainTheorems.lean`, matching García-Lucas and Margolis (`arXiv:2306.06957`, Problem 5.6;
*Forum Mathematicum* 36(5), 2024) and Kao and Sun (`arXiv:2611.38589`).
Kept with minimal imports and byte-identical declarations matching `Challenge.lean`.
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

end ModularIsomorphismVarieties
