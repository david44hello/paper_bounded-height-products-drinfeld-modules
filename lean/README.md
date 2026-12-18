# Lean proofs: bounded height theorems for Drinfeld modules and abelian t-modules

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules).

Lean 4 proves, with Lean's three standard axioms only and no custom axioms:

- **Theorems 3.1 and 3.2**, over a locally compact non-archimedean field with discrete value group, with coordinates for the scalar extension and an abstract finite box of coefficients: the Auerbach-type basis and the simultaneous Dirichlet approximation, with the exact cancellation of the residue degree and ramification index.
- **Proposition 5.2**: Denis's formula `Φ(t^d) = (t I_d + N)^d + B_1 τ` on the Carlitz tensor power `C^{⊗d}`, with `B_1` lower unitriangular of determinant `1`.
- **Theorem 1.6(2)**: in `C^{⊗p}`, the subspaces `H_k` are not invariant under `Φ(t)`, are invariant under `Φ(t^p)`, and contain a Zariski-dense set of torsion points (without Lemma 5.3).
- From height-machine and geometric facts that enter as explicit hypotheses: the height arguments of **Lemma 2.1** (1)–(4), **Propositions 2.2(4)**, **2.5** and **4.1**, inequality **(4.2)** from Theorems 3.1 and 3.2, and the deductions of **Theorem 1.2** (Section 4.2) and **Theorem 1.1**.

Theorem 1.4, Theorem 1.6(1), Lemma 5.3, Propositions 2.2(1)–(3) and 2.4, and the structure theory of Drinfeld modules and `t`-modules are not formalized. What is proved, what each result assumes, what is outside the formalization, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 34 mapped rows (10 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
