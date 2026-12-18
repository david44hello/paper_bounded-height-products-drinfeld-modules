-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import DrinfeldBoundedHeight.Proofs.CanonicalHeight
public import DrinfeldBoundedHeight.Proofs.Extension
public import DrinfeldBoundedHeight.Proofs.Auerbach
public import DrinfeldBoundedHeight.Proofs.Dirichlet
public import DrinfeldBoundedHeight.Proofs.Engines
public import DrinfeldBoundedHeight.Proofs.FlagDensity
public import DrinfeldBoundedHeight.Proofs.Carlitz
public import DrinfeldBoundedHeight.Proofs.Existence
public import DrinfeldBoundedHeight.Proofs.DirichletModules
public import DrinfeldBoundedHeight.Proofs.PropFull
public import DrinfeldBoundedHeight.Proofs.BoxSelection

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. Section 3 works over a
locally compact non-archimedean field `L` with value group `ρ^ℤ`, `ρ = ‖ϖ‖⁻¹`, uses coordinates
for the scalar extension, and an abstract finite box of coefficients. Proposition 5.2 holds over
any commutative ring with any ring endomorphism `σ` in the role of `τ`; Theorem 1.6(2) uses the
hypotheses of each statement, the density over an algebraically closed field of characteristic
`p` with `t ≠ 0` and `τ` a positive power of Frobenius. The height results are stated for
abstract points with real-valued functions as heights: the paper's Drinfeld modules,
`t`-modules, function-field heights and curves in `𝔾_a^g` are not in Lean's library, and the
facts about them that a proof uses are explicit hypotheses.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

/-! ## Lemma 2.1: the canonical height as a limit -/

/-- Lemma 2.1(1): if `|h(f(y)) - D h(y)| ≤ c` for all `y` with `D > 1`, then
`ĥ(x) = lim D^{-n} h(f^n(x))` exists, `|D^{-n} h(f^n(x)) - ĥ(x)| ≤ c / ((D - 1) D^n)`,
`|ĥ(x) - h(x)| ≤ c / (D - 1)`, and `ĥ(f(x)) = D ĥ(x)`. (For a Drinfeld module, `f = φ(a_0)`,
`D = |a_0|_∞^r` and `h` is the Weil height.) -/
theorem lemma_2_1_i {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) :
    ∃ hhat : X → ℝ,
      (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) ∧
      (∀ x (n : ℕ), |h (f^[n] x) / D ^ n - hhat x| ≤ c / ((D - 1) * D ^ n)) ∧
      (∀ x, |hhat x - h x| ≤ c / (D - 1)) ∧
      (∀ x, hhat (f x) = D * hhat x) :=
  lemma_2_1_i_proof f h D c hD hc

/-- Lemma 2.1(1), independence of `a_0`: for two commuting maps `f₁, f₂` (in the paper,
`φ(a_0)` and `φ(b)`) with `|h(fᵢ(y)) - Dᵢ h(y)| ≤ cᵢ` and `Dᵢ > 1`, the limits
`lim Dᵢ^{-n} h(fᵢ^n(x))` coincide. -/
theorem lemma_2_1_i_indep {X : Type*} (f₁ f₂ : X → X) (h : X → ℝ) (D₁ D₂ c₁ c₂ : ℝ)
    (hD₁ : 1 < D₁) (hD₂ : 1 < D₂)
    (hc₁ : ∀ y, |h (f₁ y) - D₁ * h y| ≤ c₁) (hc₂ : ∀ y, |h (f₂ y) - D₂ * h y| ≤ c₂)
    (hcomm : ∀ y, f₁ (f₂ y) = f₂ (f₁ y)) (x : X) (L₁ L₂ : ℝ)
    (hL₁ : Tendsto (fun n : ℕ => h (f₁^[n] x) / D₁ ^ n) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun n : ℕ => h (f₂^[n] x) / D₂ ^ n) atTop (𝓝 L₂)) :
    L₁ = L₂ :=
  lemma_2_1_i_indep_proof f₁ f₂ h D₁ D₂ c₁ c₂ hD₁ hD₂ hc₁ hc₂ hcomm x L₁ L₂ hL₁ hL₂

/-- Lemma 2.1(2): for an additive map `f` and a function `h` with `h(y + z) ≤ h(y) + h(z)` and
`h(-y) = h(y)` (as for the Weil height on `𝔾_a`, by the ultrametric inequality at every place),
the limit `ĥ` satisfies `ĥ(x ± y) ≤ ĥ(x) + ĥ(y)` and `ĥ(-x) = ĥ(x)`; in particular
`ĥ(x + ζ) = ĥ(x)` whenever `ĥ(ζ) = 0`. -/
theorem lemma_2_1_ii {X : Type*} [AddCommGroup X] (f : X →+ X) (h : X → ℝ) (D : ℝ)
    (hD : 1 < D) (hsub : ∀ y z, h (y + z) ≤ h y + h z) (hneg : ∀ y, h (-y) = h y)
    (hhat : X → ℝ) (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) :
    (∀ x y, hhat (x + y) ≤ hhat x + hhat y) ∧ (∀ x y, hhat (x - y) ≤ hhat x + hhat y) ∧
      (∀ x, hhat (-x) = hhat x) ∧ (∀ x ζ, hhat ζ = 0 → hhat (x + ζ) = hhat x) :=
  lemma_2_1_ii_proof f h D hD hsub hneg hhat hlim

/-- Lemma 2.1(3): if `|h(f(y)) - D h(y)| ≤ c`, `D > 1`, and the points of bounded height on the
forward orbit of `x` form a finite set (Northcott's property over the field `K'(x)`), then
`ĥ(x) = 0` exactly when the orbit of `x` is preperiodic, `f^{n₁}(x) = f^{n₂}(x)` with
`n₁ > n₂` (for `f = φ(a_0)`, exactly when `φ(a_0^{n₁} - a_0^{n₂})(x) = 0`). -/
theorem lemma_2_1_iii {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (hhat : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) (x : X)
    (hN : ∀ B : ℝ, {y | y ∈ Set.range (fun n : ℕ => f^[n] x) ∧ h y ≤ B}.Finite) :
    hhat x = 0 ↔ ∃ n₁ n₂ : ℕ, n₂ < n₁ ∧ f^[n₁] x = f^[n₂] x :=
  lemma_2_1_iii_proof f h D c hD hc hhat hlim x hN

/-- Lemma 2.1(4): if `φ` intertwines `f_X` and `f_Y` and `|h_Y(φ(y)) - d h_X(y)| ≤ c` (for an
isogeny `φ`, `d = deg_x(φ)`), then the limits satisfy `ĥ_Y(φ(x)) = d ĥ_X(x)`. With `c = 0` this
is also equation (4.8). -/
theorem lemma_2_1_iv {X Y : Type*} (fX : X → X) (fY : Y → Y) (φ : X → Y) (hX : X → ℝ)
    (hY : Y → ℝ) (D d c : ℝ) (hD : 1 < D) (hcomm : ∀ x, φ (fX x) = fY (φ x))
    (hφ : ∀ y, |hY (φ y) - d * hX y| ≤ c) (hatX : X → ℝ) (hatY : Y → ℝ)
    (limX : ∀ x, Tendsto (fun n : ℕ => hX (fX^[n] x) / D ^ n) atTop (𝓝 (hatX x)))
    (limY : ∀ y, Tendsto (fun n : ℕ => hY (fY^[n] y) / D ^ n) atTop (𝓝 (hatY y))) :
    ∀ x, hatY (φ x) = d * hatX x :=
  lemma_2_1_iv_proof fX fY φ hX hY D d c hD hcomm hφ hatX hatY limX limY

/-! ## Proposition 2.2(4): the canonical-height norm -/

/-- Proposition 2.2(4) (and Lemma 5.1(3)): if `ĥ ≥ 0`, `ĥ(x + y) ≤ ĥ(x) + ĥ(y)`,
`ĥ(-x) = ĥ(x)` and `r ≥ 1`, then `‖x‖ = ĥ(x)^{1/r}` satisfies `‖x ± y‖ ≤ ‖x‖ + ‖y‖`, and
`‖α(x)‖ = N ‖x‖` whenever `ĥ(α(x)) = N^r ĥ(x)` for all `x`, with `N ≥ 0`. -/
theorem prop_2_2_iv {X : Type*} [AddCommGroup X] (hhat : X → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ hhat x) (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (hneg : ∀ x, hhat (-x) = hhat x) :
    (∀ x y, hhat (x + y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ x y, hhat (x - y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ (α : X → X) (N : ℝ), 0 ≤ N → (∀ x, hhat (α x) = N ^ r * hhat x) →
        ∀ x, hhat (α x) ^ (1 / r) = N * hhat x ^ (1 / r)) :=
  prop_2_2_iv_proof hhat r hr hnn hsub hneg

/-! ## Proposition 2.5: the height lower bound on a curve -/

/-- Proposition 2.5, the deduction: let `Δ = deg 𝒟_0 ≥ 1`, `d₁ = deg f ≥ 1`, and `m, n ≥ 1`
with `n d₁ ≥ 2m` (the paper takes `m = 2 g_C + 1`, `n = ⌈2m / d₁⌉`). Given the inequality
`n Δ h(f(P)) - (n d₁ - m) h_{𝒟_0}(P) ≥ -c_RR` (Riemann–Roch: `n Δ 𝒟_1 - (n d₁ - m) 𝒟_0` has
degree `m Δ > 2 g_C`, so is base-point-free, and Weil's height machine) and the ample lower
bound `h_{𝒟_0} ≥ -c₀`, it follows that
`h(f(P)) ≥ d₁/(2Δ) h_{𝒟_0}(P) - (c_RR/(nΔ) + d₁ c₀/(2Δ))`. -/
theorem prop_2_5 {Pt : Type*} (Δ d₁ m n : ℕ) (hΔ : 1 ≤ Δ) (hd₁ : 1 ≤ d₁) (hn : 1 ≤ n)
    (hmn : 2 * m ≤ n * d₁) (hf hD0 : Pt → ℝ) (cRR c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hRR : ∀ P, -cRR ≤ (n : ℝ) * Δ * hf P - ((n : ℝ) * d₁ - m) * hD0 P)
    (hample : ∀ P, -c₀ ≤ hD0 P) :
    ∀ P, (d₁ : ℝ) / (2 * Δ) * hD0 P - (cRR / (n * Δ) + d₁ * c₀ / (2 * Δ)) ≤ hf P :=
  prop_2_5_proof Δ d₁ m n hΔ hd₁ hn hmn hf hD0 cRR c₀ hc₀ hRR hample

/-- Proposition 2.5, the local elimination step: at a place `w`, if
`W^N ≤ C Z max(Z, W)^{N-1}` with `C ≥ 1` and `Z, W ≥ 0`, then `W ≤ C Z`. -/
theorem prop_2_5_elim (N : ℕ) (hN : 1 ≤ N) (W Z C : ℝ) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hC : 1 ≤ C)
    (h : W ^ N ≤ C * Z * max Z W ^ (N - 1)) : W ≤ C * Z :=
  prop_2_5_elim_proof N hN W Z C hW hZ hC h

/-! ## Theorem 3.1: non-archimedean kernel quotient and Auerbach-type bases -/

/-- Theorem 3.1(1): let `E` be a dense subfield of the locally compact field `L`, and `W` the
`E`-points (all coordinates in `E`) of an `L`-vector space `V` with basis `b`, so that
`V = W ⊗_E L`. A function on `W` with `‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖` and `‖λ w‖ = |λ| ‖w‖`
(`λ ∈ E`) extends to exactly one seminorm on `V`. -/
theorem thm_3_1_i {L : Type*} [NontriviallyNormedField L] [LocallyCompactSpace L]
    (E : Subfield L) (hE : Dense (E : Set L)) {V : Type*} [AddCommGroup V] [Module L V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hnn : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, 0 ≤ nrm w)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w) :
    ∃! p : Seminorm L V, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, p w = nrm w :=
  thm_3_1_i_proof E hE b nrm hnn hadd hsmul

/-- Theorem 3.1(2): the nullspace of a seminorm is a subspace, and the seminorm descends to a
strictly definite seminorm (a norm) on the quotient. -/
theorem thm_3_1_ii {L : Type*} [NormedField L] {V : Type*} [AddCommGroup V] [Module L V]
    (p : Seminorm L V) :
    ∃ Mnull : Submodule L V, (∀ v, v ∈ Mnull ↔ p v = 0) ∧
      ∃ pbar : Seminorm L (V ⧸ Mnull), (∀ v, pbar (Submodule.Quotient.mk v) = p v) ∧
        ∀ w, pbar w = 0 → w = 0 :=
  thm_3_1_ii_proof p

/-- Theorem 3.1(3): let `L` be a locally compact non-archimedean field whose nonzero absolute
values are the integer powers of `‖ϖ‖ = ρ⁻¹ < 1`. A strictly definite seminorm on an `L`-space
of dimension `k' ≥ 1` has an Auerbach-type basis `e_1, …, e_{k'}`: `‖e_j‖ ≤ 1`, and
`ρ⁻¹ |λ_j| ≤ ‖∑ λ_i e_i‖` for every `j`, while `‖∑ λ_i e_i‖ ≤ k' M` whenever all `|λ_i| ≤ M`. -/
theorem thm_3_1_iii {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (p : Seminorm L V) (hdef : ∀ v, p v = 0 → v = 0) (hk : 1 ≤ Module.finrank L V) :
    ∃ e : Module.Basis (Fin (Module.finrank L V)) L V, (∀ j, p (e j) ≤ 1) ∧
      ∀ c : Fin (Module.finrank L V) → L,
        (∀ j, ‖ϖ‖ * ‖c j‖ ≤ p (∑ i, c i • e i)) ∧
          ∀ M : ℝ, (∀ i, ‖c i‖ ≤ M) → p (∑ i, c i • e i) ≤ Module.finrank L V * M :=
  thm_3_1_iii_proof ϖ hϖ hϖ1 hdisc p hdef hk

/-! ## Theorem 3.2: simultaneous Dirichlet approximation -/

/-- Theorem 3.2: let `L` be as in Theorem 3.1(3), with `ρ = ‖ϖ‖⁻¹`, and suppose the closed unit
ball is covered by `Q = ρ^e` translates of the ball of radius `‖ϖ‖` (`Q` is the size of the
residue field, `e = e_L f_L`). Let `B ⊂ L` be a finite additive subgroup (in the paper, `𝓑_D`)
with `#B = X^e` and `|α| < B_ord X` for `α ∈ B`, where `X > 1` (in the paper, `X = q^{δ₀ D}`).
For `g ≥ 2` vectors `x_1, …, x_g` spanning a subspace of dimension `≤ g - 1`, with seminorms
at most `M`, there is a nonzero `α ∈ B^g` with
`‖∑ αᵢ xᵢ‖ ≤ (g - 1) ρ³ B_ord X^{-1/(g-1)} M`. -/
theorem thm_3_2 {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    (Q e : ℕ) (he : 1 ≤ e) (hQ : (Q : ℝ) = ‖ϖ‖⁻¹ ^ e)
    (hres : ∃ reps : Finset L, reps.card = Q ∧
      ∀ x : L, ‖x‖ ≤ 1 → ∃ r ∈ reps, ‖x - r‖ ≤ ‖ϖ‖)
    (B : Finset L) (hB0 : (0 : L) ∈ B) (hBsub : ∀ a ∈ B, ∀ b ∈ B, a - b ∈ B)
    (X Bord : ℝ) (hX : 1 < X) (hcard : (B.card : ℝ) = X ^ e) (hBord : 0 < Bord)
    (hsize : ∀ a ∈ B, ‖a‖ < Bord * X)
    {V : Type*} [AddCommGroup V] [Module L V] (p : Seminorm L V)
    (g : ℕ) (hg : 2 ≤ g) (x : Fin g → V)
    (hdim : Module.finrank L (Submodule.span L (Set.range x)) ≤ g - 1)
    (M : ℝ) (hM : ∀ i, p (x i) ≤ M) :
    ∃ α : Fin g → L, (∀ i, α i ∈ B) ∧ α ≠ 0 ∧
      p (∑ i, α i • x i) ≤ ((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1)) * M :=
  thm_3_2_proof ϖ hϖ hϖ1 hdisc Q e he hQ hres B hB0 hBsub X Bord hX hcard hBord hsize p g hg x hdim M hM

/-- Inequality (4.2) of Proposition 4.1, from Theorems 3.1 and 3.2. `R` (the endomorphism ring)
embeds in `L` by `ι`, with fraction field `E` dense in `L`; points form an `R`-module `Xpt`
with a canonical height `ĥ ≥ 0` that is subadditive, even and homogeneous,
`ĥ(α x) = |ι α|^r ĥ(x)` (Lemma 2.1(2), Proposition 2.2(3)). If `y_1, …, y_g` satisfy a nonzero
relation `∑ βᵢ yᵢ = 0` (Proposition 2.4(3)) and `B ⊂ R` is as in Theorem 3.2 (in the paper,
`𝓑_D`), then some nonzero `α ∈ B^g` has
`ĥ(∑ αᵢ yᵢ) ≤ ((g - 1) ρ³ B_ord X^{-1/(g-1)})^r M` whenever all `ĥ(yᵢ) ≤ M`. -/
theorem eq_4_2 {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    (Q e : ℕ) (he : 1 ≤ e) (hQ : (Q : ℝ) = ‖ϖ‖⁻¹ ^ e)
    (hres : ∃ reps : Finset L, reps.card = Q ∧
      ∀ x : L, ‖x‖ ≤ 1 → ∃ r ∈ reps, ‖x - r‖ ≤ ‖ϖ‖)
    {R : Type*} [CommRing R] [IsDomain R] (ι : R →+* L) (hι : Function.Injective ι)
    (hdense : Dense (Set.range (fun z : R × R => ι z.1 / ι z.2)))
    (B : Finset R) (hB0 : (0 : R) ∈ B) (hBsub : ∀ a ∈ B, ∀ b ∈ B, a - b ∈ B)
    (X Bord : ℝ) (hX : 1 < X) (hcard : (B.card : ℝ) = X ^ e) (hBord : 0 < Bord)
    (hsize : ∀ a ∈ B, ‖ι a‖ < Bord * X)
    {Xpt : Type*} [AddCommGroup Xpt] [Module R Xpt] (hhat : Xpt → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ hhat x) (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (hneg : ∀ x, hhat (-x) = hhat x) (hhom : ∀ (a : R) (x : Xpt), hhat (a • x) = ‖ι a‖ ^ r * hhat x)
    (g : ℕ) (hg : 2 ≤ g) (y : Fin g → Xpt) (β : Fin g → R) (hβ : β ≠ 0)
    (hrel : ∑ i, β i • y i = 0) (M : ℝ) (hM : ∀ i, hhat (y i) ≤ M) :
    ∃ α : Fin g → R, (∀ i, α i ∈ B) ∧ α ≠ 0 ∧
      hhat (∑ i, α i • y i) ≤
        (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r * M :=
  h6_eq_4_2_core ϖ hϖ hϖ1 hdisc Q e he hQ hres ι hι hdense B hB0 hBsub X Bord hX hcard hBord
    hsize hhat r hr hnn hsub hneg hhom g hg y β hβ hrel M hM
    (fun E hE nrm h1 h2 h3 => thm_3_1_i E hE (Pi.basisFun L (Fin g)) nrm h1 h2 h3)
    (fun B hB0 hBsub X Bord hX hcard hBord hsize V _ _ p g hg x hdim M hM =>
      thm_3_2 ϖ hϖ hϖ1 hdisc Q e he hQ hres B hB0 hBsub X Bord hX hcard hBord hsize p g hg x hdim
        M hM)

/-! ## Section 4: the bounded height deductions -/

/-- Proposition 4.1 (`g ≥ 2`), the deduction. Points of `𝔾_a^g` form `Pt` and points of `𝔾_a`
form `X`; `hhat` is `ĥ_{φ^g}`, `weil` is `h_{𝒟_0} = h`, `hX` is `ĥ_φ`, `Hset` is the union of
the proper `φ^g`-algebraic subgroups, and `T` is the finite family of additive maps
`f_α = ∑ αᵢ(xᵢ)`, `α ∈ 𝓑_D^g ∖ {0}`. The hypotheses are the facts the proof uses:
Lemma 2.1(1),(2) (`hsub`, `hXsub`, `hweil`), the lower bound (4.1) from Proposition 2.5 and
Lemma 2.1(1), the Dirichlet output (4.2) from Theorem 3.2 and Proposition 2.4(3), and the
perturbation bound `ĥ_φ(f_α(Q)) ≤ (B_ord q^{δ₀ D})^r ĥ_{φ^g}(Q) = K ĥ_{φ^g}(Q)`. Then the
`ε₀`-tube bound holds with `ε₀ = min(1/2, 1/(8Δ g K))` and
`B₀ = max(1, 16Δ/3 (C_max + (1 + g/(2Δ)) C_φ))`. -/
theorem prop_4_1 {Pt X : Type*} [AddCommGroup Pt] [AddCommGroup X] (g : ℕ) (hg : 2 ≤ g)
    (hhat weil : Pt → ℝ) (hX : X → ℝ) (curve Hset : Set Pt) (T : Set (Pt →+ X))
    (Δ Cmax Cφ K : ℝ) (hΔ : 0 < Δ) (hK : 0 < K)
    (hsub : ∀ P Q, hhat (P - Q) ≤ hhat P + hhat Q)
    (hXsub : ∀ x y, hX (x + y) ≤ hX x + hX y)
    (hweil : ∀ P ∈ curve, hhat P - g * Cφ ≤ weil P)
    (h41 : ∀ f ∈ T, ∀ P ∈ curve, weil P / (2 * Δ) - Cmax - Cφ ≤ hX (f P))
    (h42 : ∀ PH ∈ Hset, ∃ f ∈ T, hX (f PH) ≤ hhat PH / (8 * Δ))
    (hpert : ∀ f ∈ T, ∀ Q, hX (f Q) ≤ K * hhat Q) :
    TubeBound hhat curve Hset (min (1 / 2) (1 / (8 * Δ * g * K)))
      (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ))) :=
  prop_4_1_proof g hg hhat weil hX curve Hset T Δ Cmax Cφ K hΔ hK hsub hXsub hweil h41 h42 hpert

/-- Proposition 4.1 (`g ≥ 2`) from its module-level inputs. Points of `𝔾_a` form an `R`-module
`Xpt` (`R` the endomorphism ring, embedded in `L` by `ι` with dense fraction field); `h` is the
canonical height `ĥ_φ` on `𝔾_a`, nonnegative, subadditive, even and homogeneous,
`h(a x) = |ι a|^r h(x)` (Lemma 2.1(2), Proposition 2.2(3)); a point of `𝔾_a^g` is `P : Fin g → Xpt`
with `ĥ_{φ^g}(P) = ∑ h(Pᵢ)`. Every point of `Hset` satisfies a nonzero relation
`∑ βᵢ Pᵢ = 0` (Proposition 2.4(3)); `weil` is `h_{𝒟_0}` with `ĥ_{φ^g} - g C_φ ≤ h_{𝒟_0}` on the
curve; the lower bound (4.1) holds for every nonzero `α ∈ B^g`; and `D` is chosen so that
`((g - 1) ρ³ B_ord X^{-1/(g-1)})^r ≤ 1/(8Δ)`. Then the tube bound holds with
`ε₀ = min(1/2, 1/(8Δ g (B_ord X)^r))` and `B₀ = max(1, 16Δ/3 (C_max + (1 + g/(2Δ)) C_φ))`.
Inequality (4.2) and the perturbation bound are proved here, not assumed. -/
theorem prop_4_1_full {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    (Q e : ℕ) (he : 1 ≤ e) (hQ : (Q : ℝ) = ‖ϖ‖⁻¹ ^ e)
    (hres : ∃ reps : Finset L, reps.card = Q ∧
      ∀ x : L, ‖x‖ ≤ 1 → ∃ r ∈ reps, ‖x - r‖ ≤ ‖ϖ‖)
    {R : Type*} [CommRing R] [IsDomain R] (ι : R →+* L) (hι : Function.Injective ι)
    (hdense : Dense (Set.range (fun z : R × R => ι z.1 / ι z.2)))
    (B : Finset R) (hB0 : (0 : R) ∈ B) (hBsub : ∀ a ∈ B, ∀ b ∈ B, a - b ∈ B)
    (X Bord : ℝ) (hX : 1 < X) (hcard : (B.card : ℝ) = X ^ e) (hBord : 0 < Bord)
    (hsize : ∀ a ∈ B, ‖ι a‖ < Bord * X)
    {Xpt : Type*} [AddCommGroup Xpt] [Module R Xpt] (h : Xpt → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ h x) (hsub : ∀ x y, h (x + y) ≤ h x + h y)
    (hneg : ∀ x, h (-x) = h x) (hhom : ∀ (a : R) (x : Xpt), h (a • x) = ‖ι a‖ ^ r * h x)
    (g : ℕ) (hg : 2 ≤ g) (weil : (Fin g → Xpt) → ℝ) (curve Hset : Set (Fin g → Xpt))
    (Δ Cmax Cφ : ℝ) (hΔ : 0 < Δ)
    (hrel : ∀ PH ∈ Hset, ∃ β : Fin g → R, β ≠ 0 ∧ ∑ i, β i • PH i = 0)
    (hweil : ∀ P ∈ curve, (∑ i, h (P i)) - g * Cφ ≤ weil P)
    (h41 : ∀ α : Fin g → R, (∀ i, α i ∈ B) → α ≠ 0 → ∀ P ∈ curve,
      weil P / (2 * Δ) - Cmax - Cφ ≤ h (∑ i, α i • P i))
    (hsmall : (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r ≤ 1 / (8 * Δ)) :
    TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset
      (min (1 / 2) (1 / (8 * Δ * g * (Bord * X) ^ r)))
      (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ))) :=
  p_prop_4_1_full_core ϖ hϖ hϖ1 hdisc Q e he hQ hres ι hι hdense B hB0 hBsub X Bord hX hcard
    hBord hsize h r hr hnn hsub hneg hhom g hg weil curve Hset Δ Cmax Cφ hΔ hrel hweil h41 hsmall
    (eq_4_2 ϖ hϖ hϖ1 hdisc Q e he hQ hres ι hι hdense B hB0 hBsub X Bord hX hcard
      hBord hsize h r hr hnn hsub hneg hhom g hg)

/-- Proposition 4.1, existence form: there exist `ε₀ > 0` and `B₀` with the tube bound. Inputs as in
`prop_4_1_full`, except that the box is not fixed: boxes `B` as in Theorem 3.2 exist for
arbitrarily large `X` with a common `B_ord` (the paper's `𝓑_D`, `X = q^{δ₀ D}`), and the lower
bound (4.1) holds with slope `1/(2Δ)` and an additive constant depending on the nonzero tuple `α`
(Proposition 2.5 for `f_α`). Lean chooses one large box and the finite maximum `C_max(D)`. -/
theorem prop_4_1_exists {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    (Q e : ℕ) (he : 1 ≤ e) (hQ : (Q : ℝ) = ‖ϖ‖⁻¹ ^ e)
    (hres : ∃ reps : Finset L, reps.card = Q ∧
      ∀ x : L, ‖x‖ ≤ 1 → ∃ r ∈ reps, ‖x - r‖ ≤ ‖ϖ‖)
    {R : Type*} [CommRing R] [IsDomain R] (ι : R →+* L) (hι : Function.Injective ι)
    (hdense : Dense (Set.range (fun z : R × R => ι z.1 / ι z.2)))
    (Bord : ℝ) (hBord : 0 < Bord)
    (hboxes : ∀ Y : ℝ, ∃ X : ℝ, Y ≤ X ∧ 1 < X ∧ ∃ B : Finset R,
      (0 : R) ∈ B ∧ (∀ a ∈ B, ∀ b ∈ B, a - b ∈ B) ∧
      (B.card : ℝ) = X ^ e ∧ ∀ a ∈ B, ‖ι a‖ < Bord * X)
    {Xpt : Type*} [AddCommGroup Xpt] [Module R Xpt] (h : Xpt → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ h x) (hsub : ∀ x y, h (x + y) ≤ h x + h y)
    (hneg : ∀ x, h (-x) = h x) (hhom : ∀ (a : R) (x : Xpt), h (a • x) = ‖ι a‖ ^ r * h x)
    (g : ℕ) (hg : 2 ≤ g) (weil : (Fin g → Xpt) → ℝ) (curve Hset : Set (Fin g → Xpt))
    (Δ Cφ : ℝ) (hΔ : 0 < Δ)
    (hrel : ∀ PH ∈ Hset, ∃ β : Fin g → R, β ≠ 0 ∧ ∑ i, β i • PH i = 0)
    (hweil : ∀ P ∈ curve, (∑ i, h (P i)) - g * Cφ ≤ weil P)
    (hlower : ∀ α : Fin g → R, α ≠ 0 → ∃ C : ℝ, ∀ P ∈ curve,
      weil P / (2 * Δ) - C - Cφ ≤ h (∑ i, α i • P i)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset ε₀ B₀ :=
  p_box_selection ϖ ι e Bord hBord hboxes h r hr g hg weil curve Hset Δ Cφ hΔ hlower
    (fun X hX B hB0 hBsub hcard hsize Cmax h41 hsmall =>
      prop_4_1_full ϖ hϖ hϖ1 hdisc Q e he hQ hres ι hι hdense B hB0 hBsub X Bord hX hcard
        hBord hsize h r hr hnn hsub hneg hhom g hg weil curve Hset Δ Cmax Cφ hΔ
        hrel hweil h41 hsmall)

/-- Proposition 4.1, the case `g = 1`: every point of a proper subgroup is torsion, so has
height `0`; with Lemma 2.1(2),(3) the `1/2`-tube bound holds with `B₀ = 1/2`. -/
theorem prop_4_1_g1 {Pt : Type*} [AddCommGroup Pt] (hhat : Pt → ℝ) (curve Hset : Set Pt)
    (hsub : ∀ P Q, hhat (P + Q) ≤ hhat P + hhat Q) (hzero : ∀ PH ∈ Hset, hhat PH = 0) :
    TubeBound hhat curve Hset (1 / 2) (1 / 2) :=
  prop_4_1_g1_proof hhat curve Hset hsub hzero

/-- Section 4.2, the deduction of Theorem 1.2 from Proposition 4.1 (and the same final step in
Corollary 1.3 and Theorem 1.5). For each isogeny class `ν` (in Corollary 1.3, each class
`𝒞_α`; in Theorem 1.5, each block), `proj ν` is the map `φ_ν ∘ π_ν` to the class, which sends
the curve into `C_ν` (`hcurve`); every point of the union `Hset` of proper subgroups maps into
the union `Hν ν` of proper subgroups for some class (`hsplit`, Proposition 2.4(2)); the
`ε_ν`-tube bound holds for each class (`htube`, Proposition 4.1); and the comparisons (4.6),
`ĥ_ν(proj Q) ≤ d_{ν,max} ĥ(Q)`, and (4.7), `ĥ_ν(proj P) ≥ c₁ ĥ(P) - c₂` on the curve, hold.
Then the `ε₀`-tube bound holds for every `ε₀ ≤ ε_ν min(1, c₁)/(2 d_{ν,max})` and every
`B₀ ≥ max(1, 2c₂/c₁, (B_ν + c₂)/c₁)`. -/
theorem sec_4_2_reduction {Pt : Type*} [AddCommGroup Pt] {s : ℕ} {Pt' : Fin s → Type*}
    [∀ ν, AddCommGroup (Pt' ν)] (hhat : Pt → ℝ) (hν : ∀ ν, Pt' ν → ℝ)
    (proj : ∀ ν, Pt →+ Pt' ν) (curve Hset : Set Pt) (curveν Hν : ∀ ν, Set (Pt' ν))
    (ε B dmax : Fin s → ℝ) (c₁ c₂ : ℝ) (hε : ∀ ν, 0 ≤ ε ν) (hdmax : ∀ ν, 0 < dmax ν)
    (hc₁ : 0 < c₁)
    (htube : ∀ ν, TubeBound (hν ν) (curveν ν) (Hν ν) (ε ν) (B ν))
    (hcurve : ∀ ν, ∀ P ∈ curve, proj ν P ∈ curveν ν)
    (hsplit : ∀ PH ∈ Hset, ∃ ν, proj ν PH ∈ Hν ν)
    (h46 : ∀ ν Q, hν ν (proj ν Q) ≤ dmax ν * hhat Q)
    (h47 : ∀ ν, ∀ P ∈ curve, c₁ * hhat P - c₂ ≤ hν ν (proj ν P))
    (ε₀ B₀ : ℝ) (hε₀ : ∀ ν, ε₀ ≤ ε ν * min 1 c₁ / (2 * dmax ν))
    (hB₀ : 1 ≤ B₀ ∧ 2 * c₂ / c₁ ≤ B₀ ∧ ∀ ν, (B ν + c₂) / c₁ ≤ B₀) :
    TubeBound hhat curve Hset ε₀ B₀ :=
  sec_4_2_reduction_proof hhat hν proj curve Hset curveν Hν ε B dmax c₁ c₂ hε hdmax hc₁ htube hcurve hsplit h46 h47 ε₀ B₀ hε₀ hB₀

/-- Theorem 1.2, existence form (Section 4.2): with the inputs of `sec_4_2_reduction` and a
positive `ε_ν` for every class, there exist `ε₀ > 0` and `B₀` such that the `ε₀`-tube bound holds
(take the minimum and maximum over the finitely many classes). -/
theorem thm_1_2_exists {Pt : Type*} [AddCommGroup Pt] {s : ℕ} {Pt' : Fin s → Type*}
    [∀ ν, AddCommGroup (Pt' ν)] (hhat : Pt → ℝ) (hν : ∀ ν, Pt' ν → ℝ)
    (proj : ∀ ν, Pt →+ Pt' ν) (curve Hset : Set Pt) (curveν Hν : ∀ ν, Set (Pt' ν))
    (ε B dmax : Fin s → ℝ) (c₁ c₂ : ℝ) (hε : ∀ ν, 0 < ε ν) (hdmax : ∀ ν, 0 < dmax ν)
    (hc₁ : 0 < c₁)
    (htube : ∀ ν, TubeBound (hν ν) (curveν ν) (Hν ν) (ε ν) (B ν))
    (hcurve : ∀ ν, ∀ P ∈ curve, proj ν P ∈ curveν ν)
    (hsplit : ∀ PH ∈ Hset, ∃ ν, proj ν PH ∈ Hν ν)
    (h46 : ∀ ν Q, hν ν (proj ν Q) ≤ dmax ν * hhat Q)
    (h47 : ∀ ν, ∀ P ∈ curve, c₁ * hhat P - c₂ ≤ hν ν (proj ν P)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, TubeBound hhat curve Hset ε₀ B₀ :=
  thm_1_2_exists_proof hhat hν proj curve Hset curveν Hν ε B dmax c₁ c₂ hε hdmax hc₁ htube hcurve hsplit h46 h47

/-- Theorem 1.1 from Theorem 1.2: taking `Q = 0` (with `ĥ(0) = 0`) in the `ε₀`-tube bound, and
using `|h - ĥ| ≤ ∑ C_{φᵢ}` (Lemma 2.1(1)), every point of `C ∩ 𝓗` has `ĥ(P) ≤ B₀` and
`h(P) ≤ B₀ + ∑ C_{φᵢ}`. -/
theorem thm_1_1_from_1_2 {Pt : Type*} [AddCommGroup Pt] (hhat weil : Pt → ℝ)
    (curve Hset : Set Pt) (ε₀ B₀ Csum : ℝ) (hε₀ : 0 ≤ ε₀)
    (htube : TubeBound hhat curve Hset ε₀ B₀) (hzero : hhat 0 = 0)
    (hcomp : ∀ P, |weil P - hhat P| ≤ Csum) :
    ∀ P ∈ curve ∩ Hset, hhat P ≤ B₀ ∧ weil P ≤ B₀ + Csum :=
  thm_1_1_from_1_2_proof hhat weil curve Hset ε₀ B₀ Csum hε₀ htube hzero hcomp

/-! ## Proposition 5.2: Denis's formula on `C^{⊗d}` -/

/-- Proposition 5.2: `Φ(t^d) = (t I_d + N)^d + B_1 τ` on `C^{⊗d}`, as an identity of additive
maps of points, over any commutative ring `R` with any ring endomorphism `σ` in the role of `τ`.
(Taking `R` a polynomial ring over `𝔽_q[t]` in independent variables `x_{i,n}` with
`σ(t) = t^q` and `σ(x_{i,n}) = x_{i,n+1}` recovers the identity of coefficients in
`M_d(𝔽_q[t]){τ}`; in particular no `τ^2, τ^3, …` terms occur.) -/
theorem prop_5_2 {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) (x : Fin d → R) :
    (carlitzT σ t d)^[d] x =
      ((t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ d) *ᵥ x +
        denisB1 σ t d *ᵥ (fun i => σ (x i)) :=
  prop_5_2_proof σ t d x

/-- Proposition 5.2: the matrix `B_1` is lower unitriangular, hence has determinant `1`. -/
theorem prop_5_2_B1 {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) :
    (∀ i k : Fin d, (i : ℕ) < k → denisB1 σ t d i k = 0) ∧ (∀ i, denisB1 σ t d i i = 1) ∧
      (denisB1 σ t d).det = 1 :=
  prop_5_2_B1_proof σ t d

/-! ## Theorem 1.6(2): the subspaces `H_k` of `C^{⊗p}` -/

/-- Theorem 1.6(2): in characteristic `p`, `(t I_p + N)^p = t^p I_p`. -/
theorem thm_1_6_ii_frobenius {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t : R) :
    (t • (1 : Matrix (Fin p) (Fin p) R) + nilJordan p) ^ p = t ^ p • (1 : Matrix (Fin p) (Fin p) R) :=
  thm_1_6_ii_frobenius_proof p t

/-- Theorem 1.6(2): in characteristic `p`, `Φ(t^p) = t^p I_p + B_1 τ` on `C^{⊗p}`. -/
theorem thm_1_6_ii_tp {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (x : Fin p → R) :
    (carlitzT σ t p)^[p] x = t ^ p • x + denisB1 σ t p *ᵥ (fun i => σ (x i)) :=
  thm_1_6_ii_tp_proof p σ t x

/-- Theorem 1.6(2): for `1 ≤ k < d`, the subspace `H_k` is not invariant under `Φ(t)`
(the paper's case is `d = p`). -/
theorem thm_1_6_ii_not_stable {R : Type*} [CommRing R] [Nontrivial R] (σ : R →+* R) (t : R)
    (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    ∃ x ∈ coordSubspace (R := R) d k, carlitzT σ t d x ∉ coordSubspace (R := R) d k :=
  thm_1_6_ii_not_stable_proof σ t d k hk1 hkd

/-- Theorem 1.6(2): in characteristic `p`, the subspace `H_k` is invariant under `Φ(t^p)`. -/
theorem thm_1_6_ii_stable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (k : ℕ) :
    ∀ x ∈ coordSubspace (R := R) p k, (carlitzT σ t p)^[p] x ∈ coordSubspace (R := R) p k :=
  thm_1_6_ii_stable_proof p σ t k

/-- Theorem 1.6(2): `H_k` contains a Zariski-dense set of torsion points of `C^{⊗p}`. Here `K` is
algebraically closed of characteristic `p`, `τ` acts by `x ↦ x^q` with `q = p^f`, `f ≥ 1`, and
`t ≠ 0`. The dense set is the set of points of `H_k` killed by `Φ(t^n) = Φ(t)^n` for some `n`,
which is a subset of the torsion points; this subset is already Zariski-dense in `H_k`. -/
theorem thm_1_6_ii_dense_torsion {K : Type*} [Field K] [IsAlgClosed K] (p f : ℕ)
    [Fact p.Prime] [CharP K p] (hf : 1 ≤ f) (t : K) (ht : t ≠ 0) (k : ℕ) (hk1 : 1 ≤ k)
    (hkp : k < p) :
    ZariskiDenseIn
      {x | x ∈ coordSubspace (R := K) p k ∧
        ∃ n : ℕ, (carlitzT (iterateFrobenius K p f) t p)^[n] x = 0}
      (coordSubspace (R := K) p k) :=
  thm_1_6_ii_dense_torsion_proof p f hf t ht k hk1 hkp

end DrinfeldBoundedHeight
