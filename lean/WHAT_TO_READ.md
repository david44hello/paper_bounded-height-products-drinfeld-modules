# What to read

This folder proves in Lean 4 the paper's local-field engine (Theorems 3.1 and 3.2), Denis's matrix formula on the Carlitz tensor powers (Proposition 5.2), the statements about the subspaces `H_k` of `C^{⊗p}` in Theorem 1.6(2), and the height arguments by which the paper proves its bounded height theorems (Lemma 2.1, Propositions 2.2(4), 2.5 and 4.1, inequality (4.2) and Section 4.2, giving Theorems 1.1 and 1.2). Lean's library has heights over number fields and skew polynomial rings, but not the paper's Drinfeld modules, abelian `t`-modules, Weil heights over function fields, or curves in `𝔾_a^g` and their algebraic subgroups; these are not built here. The height results are stated for abstract types of points carrying real-valued functions in the role of the Weil and canonical heights, and the height-machine and geometric facts that each proof uses enter its statement as explicit, named hypotheses. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized; its line numbers refer to the LaTeX source of the paper's first public version.

## The definitions

`DrinfeldBoundedHeight/Defs/Basic.lean`:

- `TubeBound hhat curve Hset ε B`: every point `P` of `curve` with a decomposition `P = P_H + Q`, `P_H ∈ Hset` and `ĥ(Q) ≤ ε · max(1, ĥ(P))` has `ĥ(P) ≤ B` (the `ε`-tube bound of Theorems 1.2, 1.4 and 1.5).
- `nilJordan d` is the nilpotent Jordan block `N = ∑ U_{i,i+1}`, and `cornerUnit d` is the matrix unit `U_{d,1}`.
- `carlitzT σ t d x = (t I_d + N) x + U_{d,1} x^{(1)}` is the action of `t` on the points of `C^{⊗d}`, where `x^{(1)}` applies the ring endomorphism `σ` to each coordinate (the paper's case: `σ(x) = x^q` on `K̄`).
- `denisB1 σ t d = ∑_{j<d} (t I_d + N)^j U_{d,1} (σ(t) I_d + N)^{d-1-j}` is the matrix `B_1` of the proof of Proposition 5.2.
- `coordSubspace d k` is `H_k = {x : x_1 = ⋯ = x_k = 0}`.
- `ZariskiDenseIn S Y`: every polynomial that vanishes on `S` vanishes on `Y`.

## Proved

Each item names the theorem, what it assumes beyond its own variables, and what it proves.

Section 3 (for a seminorm on a vector space over a locally compact non-archimedean field `L` whose nonzero absolute values are the integer powers of `‖ϖ‖ = ρ⁻¹ < 1`; the scalar extension `W ⊗_E L` is taken in coordinates, and the paper's box `𝓑_D` is an abstract finite additive subgroup):

- **Theorem 3.1(1)** (`thm_3_1_i`): for a dense subfield `E` of `L` and an `L`-space `V` with a finite basis, a function on the `E`-points of `V` that is nonnegative, subadditive and `E`-homogeneous is the restriction of exactly one seminorm on `V`.
- **Theorem 3.1(2)** (`thm_3_1_ii`): the nullspace of a seminorm is a subspace, and the seminorm descends to a norm on the quotient.
- **Theorem 3.1(3)** (`thm_3_1_iii`): a norm on an `L`-space of dimension `k' ≥ 1` has a basis `e_1, …, e_{k'}` with `‖e_j‖ ≤ 1`, `ρ⁻¹ |λ_j| ≤ ‖∑ λ_i e_i‖` for every `j`, and `‖∑ λ_i e_i‖ ≤ k' max |λ_i|`.
- **Theorem 3.2** (`thm_3_2`): if `Q = ρ^e` translates of the ball of radius `‖ϖ‖` cover the unit ball (the residue field has `Q` elements, `e = e_L f_L`), `B ⊂ L` is a finite additive subgroup with `#B = X^e` and `|α| < B_ord X` on `B`, `X > 1` (the paper's `𝓑_D`, with `X = q^{δ₀ D}`), and `x_1, …, x_g` (`g ≥ 2`) span a subspace of dimension at most `g - 1` with seminorms at most `M`, then some nonzero `α ∈ B^g` has `‖∑ αᵢ xᵢ‖ ≤ (g - 1) ρ³ B_ord X^{-1/(g-1)} M`.

Section 5 (a ring endomorphism `σ` plays the role of `τ` and acts on points coordinatewise):

- **Proposition 5.2** (`prop_5_2`, `prop_5_2_B1`), over any commutative ring `R` with any ring endomorphism `σ`: `Φ(t)^d(x) = (t I_d + N)^d x + B_1 x^{(1)}` for all `x`; `B_1` is lower unitriangular and `det B_1 = 1`. Taking for `R` a polynomial ring over `𝔽_q[t]` in independent variables `x_{i,n}`, with `σ(t) = t^q` and `σ(x_{i,n}) = x_{i,n+1}`, the identity of maps gives the identity of coefficients in `M_d(𝔽_q[t]){τ}`.
- **Theorem 1.6(2)**: over a commutative ring of prime characteristic `p`, with `d = p`, `(t I_p + N)^p = t^p I_p` (`thm_1_6_ii_frobenius`) and `Φ(t)^p(x) = t^p x + B_1 x^{(1)}` (`thm_1_6_ii_tp`), and every `H_k` is invariant under `Φ(t)^p = Φ(t^p)` (`thm_1_6_ii_stable`); over any nontrivial commutative ring, for `1 ≤ k < d`, the subspace `H_k` is not invariant under `Φ(t)` (`thm_1_6_ii_not_stable`; the paper's case is `d = p`). Over an algebraically closed field `K` of characteristic `p`, with `σ(x) = x^q`, `q = p^f`, `f ≥ 1`, and `t ≠ 0`, and `1 ≤ k < p`, the points of `H_k` killed by `Φ(t)^n` for some `n` are Zariski-dense in `H_k` (`thm_1_6_ii_dense_torsion`); these points are torsion points of `C^{⊗p}`. This uses neither Lemma 5.3 nor any other hypothesis.

Height arguments (for abstract points and heights; the inputs are listed with each item; in Lemma 2.1(2)–(4) the normalized limits `ĥ` are themselves inputs, namely the limits of Lemma 2.1(1)):

- **Lemma 2.1(1)** (`lemma_2_1_i`). Input: `|h(f(y)) - D h(y)| ≤ c` with `D > 1` (for a Drinfeld module, `f = φ(a₀)`, `D = |a₀|_∞^r`, `h` the Weil height). Proves: `ĥ(x) = lim D^{-n} h(fⁿ(x))` exists, with the tail bound `c / ((D - 1) Dⁿ)`, `|ĥ - h| ≤ c / (D - 1)`, and `ĥ(f(x)) = D ĥ(x)`. **Independence of `a₀`** (`lemma_2_1_i_indep`): the limits for two commuting maps with such estimates coincide.
- **Lemma 2.1(2)** (`lemma_2_1_ii`). Input: `f` additive, `h(y + z) ≤ h(y) + h(z)`, `h(-y) = h(y)`. Proves: `ĥ(x ± y) ≤ ĥ(x) + ĥ(y)`, `ĥ(-x) = ĥ(x)`, and `ĥ(x + ζ) = ĥ(x)` when `ĥ(ζ) = 0`.
- **Lemma 2.1(3)** (`lemma_2_1_iii`). Inputs: the estimate of (1) and finiteness of the bounded-height points of the orbit of `x` (Northcott's property). Proves: `ĥ(x) = 0` exactly when the orbit of `x` is preperiodic.
- **Lemma 2.1(4)** (`lemma_2_1_iv`). Input: a map `φ` intertwining the two dynamics with `|h_Y(φ(y)) - d h_X(y)| ≤ c`. Proves: `ĥ_Y(φ(x)) = d ĥ_X(x)`. With `c = 0` this is equation (4.8).
- **Proposition 2.2(4)** (`prop_2_2_iv`, also Lemma 5.1(3)). Input: `ĥ ≥ 0` subadditive and even, `r ≥ 1`. Proves: `ĥ^{1/r}` satisfies the triangle inequality, and `ĥ(α x)^{1/r} = N ĥ(x)^{1/r}` whenever `ĥ(α x) = N^r ĥ(x)` with `N ≥ 0`.
- **Proposition 2.5** (`prop_2_5`). Inputs: `n Δ h(f(P)) - (n d₁ - m) h_{𝒟₀}(P) ≥ -c_RR` and `h_{𝒟₀} ≥ -c₀` with `c₀ ≥ 0`, for `Δ, d₁, n ≥ 1` and `m` with `2m ≤ n d₁`. Proves: `h(f(P)) ≥ d₁/(2Δ) h_{𝒟₀}(P) - (c_RR/(nΔ) + d₁ c₀/(2Δ))`. The local elimination step `W ≤ C Z` from `W^N ≤ C Z max(Z, W)^{N-1}`, for `N ≥ 1`, `W, Z ≥ 0` and `C ≥ 1` (`prop_2_5_elim`), is proved outright.
- **Inequality (4.2)** (`eq_4_2`). Inputs: points form a module over a domain `R` embedded in `L` with dense fraction field; `ĥ ≥ 0` is subadditive, even and homogeneous, `ĥ(a x) = |a|^r ĥ(x)` (Proposition 2.2(3)); `y_1, …, y_g` satisfy a nonzero relation `∑ βᵢ yᵢ = 0` (Proposition 2.4(3)); `B ⊂ R` as in Theorem 3.2. Proves: some nonzero `α ∈ B^g` has `ĥ(∑ αᵢ yᵢ) ≤ ((g - 1) ρ³ B_ord X^{-1/(g-1)})^r M` whenever all `ĥ(yᵢ) ≤ M`. The proof extends the norm to `L^g` by Theorem 3.1(1), divides out the relation and applies Theorem 3.2.
- **Proposition 4.1** (`prop_4_1_exists`, `g ≥ 2`): there exist `ε₀ > 0` and `B₀` with the tube bound. Inputs as for `prop_4_1_full` below, except that boxes as in Theorem 3.2 exist for arbitrarily large `X` with a common `B_ord` (the paper's `𝓑_D`, `X = q^{δ₀ D}`), and the lower bound (4.1) holds with slope `1/(2Δ)` and an additive constant depending on the nonzero tuple `α` (Proposition 2.5 for `f_α`). Lean chooses one large box (the paper's choice of `D`) and a common upper bound `C_max(D)` of the constants over the finitely many nonzero tuples in that box; it proves existence and does not compute the constants.
- **Proposition 4.1 for a fixed box, with the paper's constants** (`prop_4_1_full`, `g ≥ 2`). Inputs: the points of `𝔾_a` form an `R`-module as in (4.2), with `ĥ_φ ≥ 0` subadditive, even and homogeneous, and `ĥ_{φ^g}(P) = ∑ ĥ_φ(Pᵢ)`; every point of the union of proper subgroups satisfies a nonzero relation `∑ βᵢ Pᵢ = 0` (Proposition 2.4(3)); `ĥ_{φ^g}(P) - g C_φ ≤ h(P)` on the curve; the lower bound (4.1) for every nonzero `α ∈ 𝓑_D^g`; and the choice of `D` with `((g - 1) ρ³ B_ord X^{-1/(g-1)})^r ≤ 1/(8Δ)`. Proves: the tube bound with the paper's `ε₀ = min(1/2, 1/(8Δ g (B_ord X)^r))` and `B₀ = max(1, 16Δ/3 (C_max + (1 + g/(2Δ)) C_φ))`. Inequality (4.2) and the perturbation bound are proved on the way, not assumed. The final step alone (`prop_4_1`), from (4.1), (4.2) and the perturbation bound for an abstract family of maps, is also stated; it serves the single blocks of Theorem 1.5. For `g = 1` (`prop_4_1_g1`): if `ĥ` is subadditive and every point of the union has height `0`, the `1/2`-tube bound holds with `B₀ = 1/2`.
- **Theorem 1.2** (`sec_4_2_reduction`, `thm_1_2_exists`). Inputs: the tube bound on every isogeny class (Proposition 4.1); the upper comparison (4.6) for every perturbation and the lower bound (4.7) on the curve; every point of a proper subgroup maps into a proper subgroup of some class (Proposition 2.4(2)). Proves: the tube bound for every `ε₀` and `B₀` satisfying the paper's inequalities, and, when every class has a positive `ε_ν`, the existence of `ε₀ > 0` and `B₀`. The same deduction is the final step of Corollary 1.3 (with `d_max = p_max`) and of Theorem 1.5.
- **Theorem 1.1** (`thm_1_1_from_1_2`). Inputs: the tube bound, `ĥ(0) = 0` and `|h - ĥ| ≤ ∑ C_{φᵢ}`. Proves: `ĥ(P) ≤ B₀` and `h(P) ≤ B₀ + ∑ C_{φᵢ}` on the intersection of the curve with the union of proper subgroups.

## What is taken as given

- **The height machine over function fields**: the bounded error `|h(φ(a₀)(y)) - |a₀|_∞^r h(y)| ≤ c₀` of the paper's proof of Lemma 2.1(1) (locally Poonen, *Compositio Math.* 97 (1995), Lemma 1, summed over the places), and its analogues for isogenies and for the polarization `S` of a regular `t`-module (Lemma 5.1(2)); the subadditivity of the Weil height on `𝔾_a`; Northcott's finiteness property (Lang, *Fundamentals of Diophantine Geometry*, 1983, Chapter 3); Weil's height machine on curves (Bombieri–Gubler, *Heights in Diophantine Geometry*, 2006, Theorem 2.3.8).
- **Riemann–Roch**: a divisor of degree at least `2 g_C + 1` on a smooth projective curve is base-point-free (Hartshorne, *Algebraic Geometry*, 1977, IV, Corollary 3.2), giving the input of Proposition 2.5.
- **Drinfeld modules and their subgroups** (the paper's Propositions 2.2(1)–(3) and 2.4, from Drinfeld's analytic uniformization and the structure of algebraic subgroups of `𝔾_a^g`): the homogeneity `ĥ(α(x)) = |α|_{∞_E}^r ĥ(x)`, the nonzero relation among the coordinates of a point of a proper subgroup, and the splitting of proper subgroups across isogeny classes; together with the paper's curve lower bounds (4.1) and (4.7), and the upper comparison from (4.6) for all perturbations.

## Not formalized

Propositions 2.2(1)–(3) and 2.4; Remark 2.3; Lemma 5.1(1); Lemma 5.3; Theorem 1.6(1) (simplicity, purity and uniformizability of `C^{⊗p}`); Corollary 1.3, Steps 1–2 (prime-to-`p` splitting and Frobenius conjugation); Theorem 1.4 as a whole (divisorial heights over higher-dimensional function fields); Corollary 4.2; and the two examples of Section 1.2 (the non-isogenous modules `U_1`, `U_2` and the equivalence of regularity with almost strict purity). These rest on Drinfeld modules, abelian `t`-modules, function-field heights, algebraic subgroups of `𝔾_a^g` and intersection theory, which are not built here. The formalized height results are stated for abstract heights and do not use Northcott's property except in Lemma 2.1(3), as in the paper's proof of Theorem 1.4.

## Other routes

- Theorem 1.6(2), density: the paper applies Lemma 5.3 (finite flat morphisms and Chow groups) to the restriction of `Φ(t^p)` to `H_k`. Lean descends the flag of coordinate subspaces instead. On each successive quotient the iterate acts by a single separable additive polynomial in one variable, which is onto with infinitely many division points over the algebraically closed field; these lift through the deeper coordinates, and a polynomial vanishing on all of them is tested one variable at a time.
- Theorem 3.1(1): Lean extends the function from the dense set of coordinates as a Lipschitz function and passes the seminorm inequalities to the closure; local compactness of `L` is not used.
- Theorem 3.2: Lean restricts to the span of the vectors and passes to the quotient by the nullspace, iterates the covering of the unit ball by `Q` translates to count the boxes, and compares finite cardinalities; the bounds hold also when the seminorm is degenerate.
- Proposition 5.2: Lean uses entry formulas for the powers of `s I + N` (zero above the `j`-th superdiagonal, one on it) and `U_{d,1} M U_{d,1} = M_{1,d} U_{d,1}` instead of the binomial expansion.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 27 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32.

`lake comparator` accepted all 27 statements in standard and `--paranoid` modes, with the bundled NanoDa and with NanoDa 0.4.32. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
