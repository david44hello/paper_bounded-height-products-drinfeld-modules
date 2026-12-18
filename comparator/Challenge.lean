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

theorem lemma_2_1_i {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) :
    ∃ hhat : X → ℝ,
      (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) ∧
      (∀ x (n : ℕ), |h (f^[n] x) / D ^ n - hhat x| ≤ c / ((D - 1) * D ^ n)) ∧
      (∀ x, |hhat x - h x| ≤ c / (D - 1)) ∧
      (∀ x, hhat (f x) = D * hhat x) := by
  sorry

theorem lemma_2_1_i_indep {X : Type*} (f₁ f₂ : X → X) (h : X → ℝ) (D₁ D₂ c₁ c₂ : ℝ)
    (hD₁ : 1 < D₁) (hD₂ : 1 < D₂)
    (hc₁ : ∀ y, |h (f₁ y) - D₁ * h y| ≤ c₁) (hc₂ : ∀ y, |h (f₂ y) - D₂ * h y| ≤ c₂)
    (hcomm : ∀ y, f₁ (f₂ y) = f₂ (f₁ y)) (x : X) (L₁ L₂ : ℝ)
    (hL₁ : Tendsto (fun n : ℕ => h (f₁^[n] x) / D₁ ^ n) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun n : ℕ => h (f₂^[n] x) / D₂ ^ n) atTop (𝓝 L₂)) :
    L₁ = L₂ := by
  sorry

theorem lemma_2_1_ii {X : Type*} [AddCommGroup X] (f : X →+ X) (h : X → ℝ) (D : ℝ)
    (hD : 1 < D) (hsub : ∀ y z, h (y + z) ≤ h y + h z) (hneg : ∀ y, h (-y) = h y)
    (hhat : X → ℝ) (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) :
    (∀ x y, hhat (x + y) ≤ hhat x + hhat y) ∧ (∀ x y, hhat (x - y) ≤ hhat x + hhat y) ∧
      (∀ x, hhat (-x) = hhat x) ∧ (∀ x ζ, hhat ζ = 0 → hhat (x + ζ) = hhat x) := by
  sorry

theorem lemma_2_1_iii {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (hhat : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) (x : X)
    (hN : ∀ B : ℝ, {y | y ∈ Set.range (fun n : ℕ => f^[n] x) ∧ h y ≤ B}.Finite) :
    hhat x = 0 ↔ ∃ n₁ n₂ : ℕ, n₂ < n₁ ∧ f^[n₁] x = f^[n₂] x := by
  sorry

theorem lemma_2_1_iv {X Y : Type*} (fX : X → X) (fY : Y → Y) (φ : X → Y) (hX : X → ℝ)
    (hY : Y → ℝ) (D d c : ℝ) (hD : 1 < D) (hcomm : ∀ x, φ (fX x) = fY (φ x))
    (hφ : ∀ y, |hY (φ y) - d * hX y| ≤ c) (hatX : X → ℝ) (hatY : Y → ℝ)
    (limX : ∀ x, Tendsto (fun n : ℕ => hX (fX^[n] x) / D ^ n) atTop (𝓝 (hatX x)))
    (limY : ∀ y, Tendsto (fun n : ℕ => hY (fY^[n] y) / D ^ n) atTop (𝓝 (hatY y))) :
    ∀ x, hatY (φ x) = d * hatX x := by
  sorry

/-! ## Proposition 2.2(4): the canonical-height norm -/

theorem prop_2_2_iv {X : Type*} [AddCommGroup X] (hhat : X → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ hhat x) (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (hneg : ∀ x, hhat (-x) = hhat x) :
    (∀ x y, hhat (x + y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ x y, hhat (x - y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ (α : X → X) (N : ℝ), 0 ≤ N → (∀ x, hhat (α x) = N ^ r * hhat x) →
        ∀ x, hhat (α x) ^ (1 / r) = N * hhat x ^ (1 / r)) := by
  sorry

/-! ## Proposition 2.5: the height lower bound on a curve -/

theorem prop_2_5 {Pt : Type*} (Δ d₁ m n : ℕ) (hΔ : 1 ≤ Δ) (hd₁ : 1 ≤ d₁) (hn : 1 ≤ n)
    (hmn : 2 * m ≤ n * d₁) (hf hD0 : Pt → ℝ) (cRR c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hRR : ∀ P, -cRR ≤ (n : ℝ) * Δ * hf P - ((n : ℝ) * d₁ - m) * hD0 P)
    (hample : ∀ P, -c₀ ≤ hD0 P) :
    ∀ P, (d₁ : ℝ) / (2 * Δ) * hD0 P - (cRR / (n * Δ) + d₁ * c₀ / (2 * Δ)) ≤ hf P := by
  sorry

theorem prop_2_5_elim (N : ℕ) (hN : 1 ≤ N) (W Z C : ℝ) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hC : 1 ≤ C)
    (h : W ^ N ≤ C * Z * max Z W ^ (N - 1)) : W ≤ C * Z := by
  sorry

/-! ## Theorem 3.1: non-archimedean kernel quotient and Auerbach-type bases -/

theorem thm_3_1_i {L : Type*} [NontriviallyNormedField L] [LocallyCompactSpace L]
    (E : Subfield L) (hE : Dense (E : Set L)) {V : Type*} [AddCommGroup V] [Module L V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hnn : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, 0 ≤ nrm w)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w) :
    ∃! p : Seminorm L V, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, p w = nrm w := by
  sorry

theorem thm_3_1_ii {L : Type*} [NormedField L] {V : Type*} [AddCommGroup V] [Module L V]
    (p : Seminorm L V) :
    ∃ Mnull : Submodule L V, (∀ v, v ∈ Mnull ↔ p v = 0) ∧
      ∃ pbar : Seminorm L (V ⧸ Mnull), (∀ v, pbar (Submodule.Quotient.mk v) = p v) ∧
        ∀ w, pbar w = 0 → w = 0 := by
  sorry

theorem thm_3_1_iii {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (p : Seminorm L V) (hdef : ∀ v, p v = 0 → v = 0) (hk : 1 ≤ Module.finrank L V) :
    ∃ e : Module.Basis (Fin (Module.finrank L V)) L V, (∀ j, p (e j) ≤ 1) ∧
      ∀ c : Fin (Module.finrank L V) → L,
        (∀ j, ‖ϖ‖ * ‖c j‖ ≤ p (∑ i, c i • e i)) ∧
          ∀ M : ℝ, (∀ i, ‖c i‖ ≤ M) → p (∑ i, c i • e i) ≤ Module.finrank L V * M := by
  sorry

/-! ## Theorem 3.2: simultaneous Dirichlet approximation -/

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
      p (∑ i, α i • x i) ≤ ((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1)) * M := by
  sorry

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
        (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r * M := by
  sorry

/-! ## Section 4: the bounded height deductions -/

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
      (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ))) := by
  sorry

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
      (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ))) := by
  sorry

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
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset ε₀ B₀ := by
  sorry

theorem prop_4_1_g1 {Pt : Type*} [AddCommGroup Pt] (hhat : Pt → ℝ) (curve Hset : Set Pt)
    (hsub : ∀ P Q, hhat (P + Q) ≤ hhat P + hhat Q) (hzero : ∀ PH ∈ Hset, hhat PH = 0) :
    TubeBound hhat curve Hset (1 / 2) (1 / 2) := by
  sorry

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
    TubeBound hhat curve Hset ε₀ B₀ := by
  sorry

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
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, TubeBound hhat curve Hset ε₀ B₀ := by
  sorry

theorem thm_1_1_from_1_2 {Pt : Type*} [AddCommGroup Pt] (hhat weil : Pt → ℝ)
    (curve Hset : Set Pt) (ε₀ B₀ Csum : ℝ) (hε₀ : 0 ≤ ε₀)
    (htube : TubeBound hhat curve Hset ε₀ B₀) (hzero : hhat 0 = 0)
    (hcomp : ∀ P, |weil P - hhat P| ≤ Csum) :
    ∀ P ∈ curve ∩ Hset, hhat P ≤ B₀ ∧ weil P ≤ B₀ + Csum := by
  sorry

/-! ## Proposition 5.2: Denis's formula on `C^{⊗d}` -/

theorem prop_5_2 {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) (x : Fin d → R) :
    (carlitzT σ t d)^[d] x =
      ((t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ d) *ᵥ x +
        denisB1 σ t d *ᵥ (fun i => σ (x i)) := by
  sorry

theorem prop_5_2_B1 {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) :
    (∀ i k : Fin d, (i : ℕ) < k → denisB1 σ t d i k = 0) ∧ (∀ i, denisB1 σ t d i i = 1) ∧
      (denisB1 σ t d).det = 1 := by
  sorry

/-! ## Theorem 1.6(2): the subspaces `H_k` of `C^{⊗p}` -/

theorem thm_1_6_ii_frobenius {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t : R) :
    (t • (1 : Matrix (Fin p) (Fin p) R) + nilJordan p) ^ p = t ^ p • (1 : Matrix (Fin p) (Fin p) R) := by
  sorry

theorem thm_1_6_ii_tp {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (x : Fin p → R) :
    (carlitzT σ t p)^[p] x = t ^ p • x + denisB1 σ t p *ᵥ (fun i => σ (x i)) := by
  sorry

theorem thm_1_6_ii_not_stable {R : Type*} [CommRing R] [Nontrivial R] (σ : R →+* R) (t : R)
    (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    ∃ x ∈ coordSubspace (R := R) d k, carlitzT σ t d x ∉ coordSubspace (R := R) d k := by
  sorry

theorem thm_1_6_ii_stable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (k : ℕ) :
    ∀ x ∈ coordSubspace (R := R) p k, (carlitzT σ t p)^[p] x ∈ coordSubspace (R := R) p k := by
  sorry

theorem thm_1_6_ii_dense_torsion {K : Type*} [Field K] [IsAlgClosed K] (p f : ℕ)
    [Fact p.Prime] [CharP K p] (hf : 1 ≤ f) (t : K) (ht : t ≠ 0) (k : ℕ) (hk1 : 1 ≤ k)
    (hkp : k < p) :
    ZariskiDenseIn
      {x | x ∈ coordSubspace (R := K) p k ∧
        ∃ n : ℕ, (carlitzT (iterateFrobenius K p f) t p)^[n] x = 0}
      (coordSubspace (R := K) p k) := by
  sorry

end DrinfeldBoundedHeight
