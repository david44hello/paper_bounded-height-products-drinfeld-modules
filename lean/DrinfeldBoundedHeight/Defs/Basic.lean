-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Definitions

Lean's library has heights over number fields and skew polynomial rings, but not the paper's
Drinfeld modules, abelian `t`-modules, Weil and Denis heights over function fields, or algebraic
curves in `𝔾_a^g` and their algebraic subgroups; these are not built here. The results on
heights are stated for abstract types of points carrying real-valued functions that play the role
of heights; the facts of the height machine and of the geometry that a proof uses enter its
statement as explicit hypotheses.

The definitions below are the few objects that the statements name.

* `TubeBound`: the `ε`-tube bounded height property of Theorems 1.2, 1.4 and 1.5.
* The Carlitz tensor power `C^{⊗d}` (Section 5.3): the matrices `N` and `U_{d,1}`, the action
  `carlitzT` of `t` on points, and Denis's matrix `denisB1`.
* The coordinate subspaces `H_k` of Theorem 1.6, and Zariski density of a set of points.

Throughout Section 5, `τ` acts on a point `x ∈ 𝔾_a^d` coordinatewise by the `q`-power Frobenius.
Here this action is an arbitrary ring endomorphism `σ` of a commutative ring `R`, applied to each
coordinate; the paper's case is `R = K̄` and `σ(x) = x^q`.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Matrix

/-! ## The `ε`-tube bounded height property -/

/-- The `ε`-tube bounded height property (Theorems 1.2, 1.4, 1.5): every point `P` of `curve`
admitting a decomposition `P = P_H + Q` with `P_H ∈ Hset` and `ĥ(Q) ≤ ε · max(1, ĥ(P))`
satisfies `ĥ(P) ≤ B`. Here `Hset` plays the role of the union of the proper algebraic
subgroups in question and `hhat` the role of the canonical height. -/
def TubeBound {Pt : Type*} [Add Pt] (hhat : Pt → ℝ) (curve Hset : Set Pt) (ε B : ℝ) : Prop :=
  ∀ P ∈ curve, ∀ PH ∈ Hset, ∀ Q : Pt, P = PH + Q → hhat Q ≤ ε * max 1 (hhat P) → hhat P ≤ B

/-! ## The Carlitz tensor power `C^{⊗d}` (Section 5.3) -/

section Carlitz

variable {R : Type*} [CommRing R]

/-- The nilpotent Jordan block `N = ∑_{i=1}^{d-1} U_{i,i+1}`: the entry `(i, j)` is `1` exactly
when `j = i + 1`. -/
def nilJordan (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- The matrix unit `U_{d,1}`: its only nonzero entry is `1`, in the last row and first column. -/
def cornerUnit (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => if (i : ℕ) + 1 = d ∧ (j : ℕ) = 0 then 1 else 0

/-- The action of `t` on the points of `C^{⊗d}`:
`Φ(t)(x) = (t I_d + N) x + U_{d,1} x^{(1)}`, where `x^{(1)}` applies `σ` to each coordinate.
This is the additive map of points defined by `Φ(t) = (t I_d + N) + U_{d,1} τ`. -/
def carlitzT (σ : R →+* R) (t : R) (d : ℕ) (x : Fin d → R) : Fin d → R :=
  (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) *ᵥ x + cornerUnit d *ᵥ (fun i => σ (x i))

/-- Denis's matrix `B_1 = ∑_{j=0}^{d-1} T_0^j U_{d,1} T_1^{d-1-j}`, where `T_0 = t I_d + N` and
`T_1 = σ(t) I_d + N` (proof of Proposition 5.2). -/
def denisB1 (σ : R →+* R) (t : R) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  ∑ j ∈ Finset.range d,
    (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d *
      (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ (d - 1 - j)

/-- The coordinate subspace `H_k = {x : x_1 = ⋯ = x_k = 0}` of Theorem 1.6 (with coordinates
indexed from `0`, these are the coordinates of index `< k`). -/
def coordSubspace (d k : ℕ) : Set (Fin d → R) :=
  {x | ∀ i : Fin d, (i : ℕ) < k → x i = 0}

end Carlitz

/-! ## Zariski density -/

section Density

variable {K : Type*} [Field K]

/-- `S` is Zariski-dense in `Y`: every polynomial vanishing on `S` vanishes on `Y`. -/
def ZariskiDenseIn {m : ℕ} (S Y : Set (Fin m → K)) : Prop :=
  ∀ P : MvPolynomial (Fin m) K, (∀ x ∈ S, MvPolynomial.eval x P = 0) →
    ∀ x ∈ Y, MvPolynomial.eval x P = 0

end Density

end DrinfeldBoundedHeight
