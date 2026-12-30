# The Bombieri–Masser–Zannier (1999) Bounded Height Theorem Extends to Arbitrary Products of Drinfeld Modules of Generic Characteristic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/FBOEQ.ZKDFY  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25770290  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25367993  
**Hexagon Math:** https://hexagonmath.org/2612.04567

## Abstract

Bombieri, Masser, and Zannier proved that if a curve in a power of the multiplicative group over Q̄ is not contained in any translate of a proper subtorus, then its points lying in proper algebraic subgroups have bounded height. In positive characteristic, Brownawell and Masser proved the analogue for curves in powers of the Carlitz module. We prove it for curves in arbitrary finite products Φ = (φ_1, …, φ_g) of Drinfeld A-modules of generic characteristic over K̄, for a global function field K, with the base ring A, the ranks, the endomorphism rings (including complex multiplication), and the isogeny classes of the factors all arbitrary. If an irreducible curve C ⊂ G_a^g is not contained in any translate of a proper connected Φ-algebraic submodule, then the points of C lying in proper Φ-algebraic subgroups (algebraic subgroups stable under Φ(A)) have effectively bounded canonical and Weil heights. We prove the stronger ε-tube form: there are effective ε_0 > 0 and B_0 such that every P = P_H + Q on C with P_H in such a subgroup and ĥ_Φ(Q) ≤ ε_0 max(1, ĥ_Φ(P)) has ĥ_Φ(P) ≤ B_0. The proof replaces the archimedean geometry of numbers by a non-archimedean Auerbach-type basis for the canonical-height norm ĥ_φ^(1/r) of each rank-r factor φ over its completed endomorphism field, combined with simultaneous Dirichlet approximation and an effective Riemann–Roch height lower bound on C. Because the boundedness argument does not rely on Northcott finiteness, the bounded height and ε-tube statements extend, with constants not claimed to be effective, to function fields of generic A-characteristic of normal projective varieties over arbitrary constant fields, with divisorial Weil heights. The method also covers, for curves not contained in any translate of a proper connected subgroup stable under an equal-degree polarization S of an unequal-rank product, all proper S-stable subgroups, which may be Frobenius-twisted and need not be Φ(A)-submodules. For A = F_q[t], the same ε-tube bound holds for points in proper factor-linear subgroups of products of polarizable abelian t-modules, including all products of Carlitz tensor powers, on curves not contained in any translate of a proper connected factor-linear subgroup; here a subgroup is factor-linear if a nontrivial F_q[a]-linear relation among the copies of one factor holds on it modulo torsion, where Φ(a) is the chosen polarization of that factor. Finally, extending an example of Demangos, we show that for every prime p, every power q of p, and every 1 ≤ k ≤ p − 1, the p-th Carlitz tensor power C^(⊗p) over F_q(t) is simple (it has no proper positive-dimensional connected Φ(A)-submodule), yet its subspace {x_1 = ⋯ = x_k = 0} is stable under Φ(t^p) (though not under Φ(t)) and contains a set of torsion points of C^(⊗p) that is Zariski-dense in the subspace.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 27 checked statements are proved unconditionally (the local elimination bound of Proposition 2.5, parts 1 to 3 of Theorem 3.1 and Theorem 3.2 in coordinates and for abstract finite coefficient boxes, Proposition 5.2 covering the iterate matrix formula and lower-unitriangularity of the transition matrix, and the five action-on-points steps of part 2 of Theorem 1.6 covering the Frobenius power identity, the prime-power action formula, non-stability under the base action, stability under the prime-power action, and Zariski-dense torsion in coordinate subspaces), and 15 (the five parts of Lemma 2.1, Proposition 2.2(4), the height lower bound of Proposition 2.5, display 4.2, the four forms of Proposition 4.1 including the single-factor case, the product-reduction and existence forms of Theorem 1.2, and the deduction of Theorem 1.1 from Theorem 1.2) are proved from the unformalized height-machine, Northcott-finiteness, Riemann–Roch, endomorphism-degree scaling, rank-deficiency, and subgroup-splitting hypotheses of Sections 2 and 4 of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1, 1.2, 1.4, 1.5, and 1.6(1), Corollary 1.3, Proposition 2.2(1)–(3), Remark 2.3, Proposition 2.4, Corollary 4.2, Lemma 5.1(1), Lemma 5.3, explicit constant computations, and the algebraic-geometry constructions of Drinfeld modules, abelian t-modules, and heights are not formalized as stated.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bounded-height-products-drinfeld-modules/

## Contents

- `paper/bounded_height_products_drinfeld_modules_v4.pdf`: the paper (v4, 34 pages).
- `paper/bounded_height_products_drinfeld_modules_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:31:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bounded-height-products-drinfeld-modules/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:25:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
