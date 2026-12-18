# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DrinfeldBoundedHeight.eq_4_2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.lemma_2_1_i` | 22, 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.lemma_2_1_i_indep` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.lemma_2_1_ii` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.lemma_2_1_iii` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.lemma_2_1_iv` | 11, 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_2_2_iv` | 28, 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_2_5` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_2_5_elim` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_4_1` | 6, 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_4_1_exists` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_4_1_full` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_4_1_g1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_5_2` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.prop_5_2_B1` | 15, 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.sec_4_2_reduction` | 3, 10, 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_1_from_1_2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_2_exists` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_6_ii_dense_torsion` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_6_ii_frobenius` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_6_ii_not_stable` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_6_ii_stable` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_1_6_ii_tp` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_3_1_i` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_3_1_ii` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_3_1_iii` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldBoundedHeight.thm_3_2` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
