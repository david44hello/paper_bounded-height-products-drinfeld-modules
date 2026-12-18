-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Simultaneous Dirichlet approximation for canonical heights

This file proves inequality (4.2) of Proposition 4.1 from the extension theorem for seminorms
(Theorem 3.1(1)) and the Dirichlet approximation theorem (Theorem 3.2), which enter as the two
hypotheses `H31` and `H32` of `h6_eq_4_2_core`.

The proof: `ν(α) = ĥ(∑ αᵢ yᵢ)^{1/r}` is subadditive and homogeneous on `R^g`, so it gives a
function on the points of `L^g` with coordinates in the fraction field `E` of `R`, which extends
to a seminorm `p` on `L^g`. The seminorm vanishes on the relation vector `ι ∘ β`. Projecting the
standard basis along `ι ∘ β` gives `g` vectors with the same seminorms, spanning a subspace of
dimension at most `g - 1`; Theorem 3.2 applied to them and to `ι(B)` gives `α`, and raising the
bound to the power `r` gives (4.2).
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

universe u

section Aux

variable {L : Type*} [NormedField L] {R : Type*} [CommRing R]
  {Xpt : Type*} [AddCommGroup Xpt] [Module R Xpt]

/-- `ν(α) = ĥ(∑ αᵢ yᵢ)^{1/r}` for `α ∈ R^g`. -/
noncomputable def h6_nu (hhat : Xpt → ℝ) (r : ℕ) {g : ℕ} (y : Fin g → Xpt)
    (α : Fin g → R) : ℝ :=
  hhat (∑ i, α i • y i) ^ ((r : ℝ)⁻¹)

lemma h6_nu_nonneg (hhat : Xpt → ℝ) (r : ℕ) {g : ℕ} (y : Fin g → Xpt)
    (hnn : ∀ x, 0 ≤ hhat x) (α : Fin g → R) : 0 ≤ h6_nu hhat r y α :=
  Real.rpow_nonneg (hnn _) _

/-- Homogeneity: `ν(c α) = |ι c| ν(α)`. -/
lemma h6_nu_smul (ι : R →+* L) (hhat : Xpt → ℝ) (r : ℕ) (hr : r ≠ 0) {g : ℕ}
    (y : Fin g → Xpt) (hnn : ∀ x, 0 ≤ hhat x)
    (hhom : ∀ (a : R) (x : Xpt), hhat (a • x) = ‖ι a‖ ^ r * hhat x)
    (c : R) (α : Fin g → R) : h6_nu hhat r y (c • α) = ‖ι c‖ * h6_nu hhat r y α := by
  have hsum : ∑ i, (c • α) i • y i = c • ∑ i, α i • y i := by
    simp [Finset.smul_sum, mul_smul]
  unfold h6_nu
  rw [hsum, hhom, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (hnn _),
    Real.pow_rpow_inv_natCast (norm_nonneg _) hr]

/-- Subadditivity: `ν(α + α') ≤ ν(α) + ν(α')`. -/
lemma h6_nu_add (hhat : Xpt → ℝ) (r : ℕ) (hr : 1 ≤ r) {g : ℕ} (y : Fin g → Xpt)
    (hnn : ∀ x, 0 ≤ hhat x) (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (α α' : Fin g → R) :
    h6_nu hhat r y (α + α') ≤ h6_nu hhat r y α + h6_nu hhat r y α' := by
  have hsum : ∑ i, (α + α') i • y i = ∑ i, α i • y i + ∑ i, α' i • y i := by
    simp [add_smul, Finset.sum_add_distrib]
  have hp0 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg r)
  have hp1 : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
  unfold h6_nu
  rw [hsum]
  calc hhat (∑ i, α i • y i + ∑ i, α' i • y i) ^ (r : ℝ)⁻¹
      ≤ (hhat (∑ i, α i • y i) + hhat (∑ i, α' i • y i)) ^ (r : ℝ)⁻¹ :=
        Real.rpow_le_rpow (hnn _) (hsub _ _) hp0
    _ ≤ _ := Real.rpow_add_le_add_rpow (hnn _) (hnn _) hp0 hp1

/-- `v ∈ L^g` has denominator `c ≠ 0` and numerators `α ∈ R^g`: `ι c * vᵢ = ι αᵢ`. -/
def h6_IsRep (ι : R →+* L) {g : ℕ} (v : Fin g → L) (c : R) (α : Fin g → R) : Prop :=
  c ≠ 0 ∧ ∀ i, ι c * v i = ι (α i)

open Classical in
/-- The function `ν(α) / |ι c|` on the points `v` with a representation `(c, α)`, and `0` on the
other points. -/
noncomputable def h6_nrm (ι : R →+* L) (hhat : Xpt → ℝ) (r : ℕ) {g : ℕ} (y : Fin g → Xpt)
    (v : Fin g → L) : ℝ :=
  if h : ∃ cα : R × (Fin g → R), h6_IsRep ι v cα.1 cα.2 then
    h6_nu hhat r y h.choose.2 / ‖ι h.choose.1‖
  else 0

lemma h6_iota_ne_zero (ι : R →+* L) (hι : Function.Injective ι) {c : R} (hc : c ≠ 0) :
    ι c ≠ 0 :=
  fun h => hc (hι (h.trans (map_zero ι).symm))

lemma h6_nrm_nonneg (ι : R →+* L) (hhat : Xpt → ℝ) (r : ℕ) {g : ℕ} (y : Fin g → Xpt)
    (hnn : ∀ x, 0 ≤ hhat x) (v : Fin g → L) : 0 ≤ h6_nrm ι hhat r y v := by
  unfold h6_nrm
  split_ifs
  · exact div_nonneg (h6_nu_nonneg hhat r y hnn _) (norm_nonneg _)
  · exact le_refl 0

/-- The value `ν(α) / |ι c|` does not depend on the representation `(c, α)`. -/
lemma h6_nrm_eq (ι : R →+* L) (hι : Function.Injective ι) (hhat : Xpt → ℝ) (r : ℕ)
    (hr : r ≠ 0) {g : ℕ} (y : Fin g → Xpt) (hnn : ∀ x, 0 ≤ hhat x)
    (hhom : ∀ (a : R) (x : Xpt), hhat (a • x) = ‖ι a‖ ^ r * hhat x)
    {v : Fin g → L} {c : R} {α : Fin g → R} (h : h6_IsRep ι v c α) :
    h6_nrm ι hhat r y v = h6_nu hhat r y α / ‖ι c‖ := by
  have hex : ∃ cα : R × (Fin g → R), h6_IsRep ι v cα.1 cα.2 := ⟨(c, α), h⟩
  rw [h6_nrm, dite_eq_left hex]
  obtain ⟨hc', hα'⟩ := hex.choose_spec
  have hcross : c • hex.choose.2 = hex.choose.1 • α := by
    funext i
    apply hι
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← hα' i, ← h.2 i]
    ring
  have hnu := congrArg (h6_nu hhat r y) hcross
  rw [h6_nu_smul ι hhat r hr y hnn hhom, h6_nu_smul ι hhat r hr y hnn hhom] at hnu
  have hc0 : ‖ι c‖ ≠ 0 := norm_ne_zero_iff.mpr (h6_iota_ne_zero ι hι h.1)
  have hc0' : ‖ι hex.choose.1‖ ≠ 0 := norm_ne_zero_iff.mpr (h6_iota_ne_zero ι hι hc')
  rw [div_eq_div_iff hc0' hc0]
  linear_combination hnu

/-- Every element of the subfield generated by `ι(R)` is a fraction `ι a / ι d`, `d ≠ 0`. -/
lemma h6_mem_closure_rep [IsDomain R] (ι : R →+* L) {x : L} (hx : x ∈ Subfield.closure (Set.range ι)) :
    ∃ d a : R, d ≠ 0 ∧ ι d * x = ι a := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hrange : Subring.closure (Set.range ι) ≤ ι.range :=
    Subring.closure_le.mpr (fun w hw => by
      obtain ⟨a, rfl⟩ := hw
      exact RingHom.mem_range_self ι a)
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (hrange hy)
  obtain ⟨b, rfl⟩ := RingHom.mem_range.mp (hrange hz)
  by_cases hb : ι b = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hb]⟩
  · exact ⟨b, a, fun h => hb (by rw [h, map_zero]), by field_simp⟩

/-- A point of `L^g` with coordinates in the subfield generated by `ι(R)` has a representation
with a common denominator. -/
lemma h6_common_rep [IsDomain R] (ι : R →+* L) {g : ℕ} {v : Fin g → L}
    (hv : ∀ i, v i ∈ Subfield.closure (Set.range ι)) :
    ∃ c : R, ∃ α : Fin g → R, h6_IsRep ι v c α := by
  choose d a hd hda using fun i => h6_mem_closure_rep ι (hv i)
  refine ⟨∏ j, d j, fun i => a i * ∏ j ∈ Finset.univ.erase i, d j,
    Finset.prod_ne_zero_iff.mpr (fun j _ => hd j), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  simp only [map_mul]
  rw [← hda i]
  ring

lemma h6_nrm_add [IsDomain R] (ι : R →+* L) (hι : Function.Injective ι) (hhat : Xpt → ℝ) (r : ℕ)
    (hr : 1 ≤ r) {g : ℕ} (y : Fin g → Xpt) (hnn : ∀ x, 0 ≤ hhat x)
    (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (hhom : ∀ (a : R) (x : Xpt), hhat (a • x) = ‖ι a‖ ^ r * hhat x)
    {v₁ v₂ : Fin g → L} {c₁ c₂ : R} {α₁ α₂ : Fin g → R} (h₁ : h6_IsRep ι v₁ c₁ α₁)
    (h₂ : h6_IsRep ι v₂ c₂ α₂) :
    h6_nrm ι hhat r y (v₁ + v₂) ≤ h6_nrm ι hhat r y v₁ + h6_nrm ι hhat r y v₂ := by
  have hr0 : r ≠ 0 := by omega
  have h₁₂ : h6_IsRep ι (v₁ + v₂) (c₁ * c₂) (c₂ • α₁ + c₁ • α₂) := by
    refine ⟨mul_ne_zero h₁.1 h₂.1, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    rw [← h₁.2 i, ← h₂.2 i]
    ring
  rw [h6_nrm_eq ι hι hhat r hr0 y hnn hhom h₁₂, h6_nrm_eq ι hι hhat r hr0 y hnn hhom h₁,
    h6_nrm_eq ι hι hhat r hr0 y hnn hhom h₂]
  have hc₁ : 0 < ‖ι c₁‖ := norm_pos_iff.mpr (h6_iota_ne_zero ι hι h₁.1)
  have hc₂ : 0 < ‖ι c₂‖ := norm_pos_iff.mpr (h6_iota_ne_zero ι hι h₂.1)
  have hle := h6_nu_add hhat r hr y hnn hsub (c₂ • α₁) (c₁ • α₂)
  rw [h6_nu_smul ι hhat r hr0 y hnn hhom, h6_nu_smul ι hhat r hr0 y hnn hhom] at hle
  rw [map_mul, norm_mul, div_add_div _ _ hc₁.ne' hc₂.ne',
    div_le_div_iff_of_pos_right (mul_pos hc₁ hc₂)]
  linarith [mul_comm (h6_nu hhat r y α₁) ‖ι c₂‖]

lemma h6_nrm_smul [IsDomain R] (ι : R →+* L) (hι : Function.Injective ι) (hhat : Xpt → ℝ) (r : ℕ)
    (hr : r ≠ 0) {g : ℕ} (y : Fin g → Xpt) (hnn : ∀ x, 0 ≤ hhat x)
    (hhom : ∀ (a : R) (x : Xpt), hhat (a • x) = ‖ι a‖ ^ r * hhat x)
    {x : L} {d a : R} (hd : d ≠ 0) (hda : ι d * x = ι a)
    {v : Fin g → L} {c : R} {α : Fin g → R} (h : h6_IsRep ι v c α) :
    h6_nrm ι hhat r y (x • v) = ‖x‖ * h6_nrm ι hhat r y v := by
  have hxv : h6_IsRep ι (x • v) (d * c) (a • α) := by
    refine ⟨mul_ne_zero hd h.1, fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← hda, ← h.2 i]
    ring
  have hd0 : 0 < ‖ι d‖ := norm_pos_iff.mpr (h6_iota_ne_zero ι hι hd)
  have hx : ‖x‖ = ‖ι a‖ / ‖ι d‖ := by
    rw [eq_div_iff hd0.ne', ← hda, norm_mul, mul_comm]
  rw [h6_nrm_eq ι hι hhat r hr y hnn hhom hxv, h6_nrm_eq ι hι hhat r hr y hnn hhom h,
    h6_nu_smul ι hhat r hr y hnn hhom, map_mul, norm_mul, hx, div_mul_div_comm]

end Aux

section Vectors

variable {L : Type*} [NormedField L]

/-- A seminorm is unchanged by adding multiples of a vector of seminorm `0`. -/
lemma h6_seminorm_sub_smul_null {V : Type*} [AddCommGroup V] [Module L V] (p : Seminorm L V)
    {w : V} (hw : p w = 0) (v : V) (s : L) : p (v - s • w) = p v := by
  have hsw : p (s • w) = 0 := by rw [map_smul_eq_mul, hw, mul_zero]
  apply le_antisymm
  · calc p (v - s • w) ≤ p v + p (s • w) := map_sub_le_add p v (s • w)
      _ = p v := by rw [hsw, add_zero]
  · calc p v = p ((v - s • w) + s • w) := by rw [sub_add_cancel]
      _ ≤ p (v - s • w) + p (s • w) := map_add_le_add p _ _
      _ = p (v - s • w) := by rw [hsw, add_zero]

/-- `g` vectors satisfying a nonzero linear relation span a subspace of dimension `≤ g - 1`. -/
lemma h6_finrank_span_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {g : ℕ}
    (x : Fin g → V) (c : Fin g → K) (hc : c ≠ 0) (hrel : ∑ i, c i • x i = 0) :
    Module.finrank K (Submodule.span K (Set.range x)) ≤ g - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K x)
  rw [Fintype.range_linearCombination, Module.finrank_fin_fun] at hrn
  have hker : LinearMap.ker (Fintype.linearCombination K x) ≠ ⊥ := by
    intro hbot
    apply hc
    have hmem : c ∈ LinearMap.ker (Fintype.linearCombination K x) := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      exact hrel
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  have h1 := Submodule.one_le_finrank_iff.mpr hker
  omega

lemma h6_sum_basisFun {g : ℕ} (v : Fin g → L) : ∑ i, v i • Pi.basisFun L (Fin g) i = v := by
  have hrepr := (Pi.basisFun L (Fin g)).sum_repr v
  simpa only [Pi.basisFun_repr] using hrepr

/-- Linear combinations of the projected basis vectors `eᵢ - tᵢ w`. -/
lemma h6_proj_sum {g : ℕ} (w t v : Fin g → L) :
    ∑ i, v i • (Pi.basisFun L (Fin g) i - t i • w) = v - (∑ i, v i * t i) • w := by
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul, h6_sum_basisFun]

end Vectors

/-- Inequality (4.2), from the statements of Theorem 3.1(1) (hypothesis `H31`, for the standard
basis of `L^g`) and of Theorem 3.2 (hypothesis `H32`). -/
theorem h6_eq_4_2_core {L : Type u} [NontriviallyNormedField L] [IsUltrametricDist L]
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
    (hrel : ∑ i, β i • y i = 0) (M : ℝ) (hM : ∀ i, hhat (y i) ≤ M)
    (H31 : ∀ (E : Subfield L), Dense (E : Set L) → ∀ (nrm : (Fin g → L) → ℝ),
      (∀ w ∈ {v : Fin g → L | ∀ i, (Pi.basisFun L (Fin g)).repr v i ∈ E}, 0 ≤ nrm w) →
      (∀ w₁ ∈ {v : Fin g → L | ∀ i, (Pi.basisFun L (Fin g)).repr v i ∈ E},
        ∀ w₂ ∈ {v : Fin g → L | ∀ i, (Pi.basisFun L (Fin g)).repr v i ∈ E},
          nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂) →
      (∀ c ∈ E, ∀ w ∈ {v : Fin g → L | ∀ i, (Pi.basisFun L (Fin g)).repr v i ∈ E},
        nrm (c • w) = ‖c‖ * nrm w) →
      ∃! p : Seminorm L (Fin g → L),
        ∀ w ∈ {v : Fin g → L | ∀ i, (Pi.basisFun L (Fin g)).repr v i ∈ E}, p w = nrm w)
    (H32 : ∀ (B : Finset L), (0 : L) ∈ B → (∀ a ∈ B, ∀ b ∈ B, a - b ∈ B) →
      ∀ (X Bord : ℝ), 1 < X → (B.card : ℝ) = X ^ e → 0 < Bord → (∀ a ∈ B, ‖a‖ < Bord * X) →
      ∀ (V : Type u) [AddCommGroup V] [Module L V] (p : Seminorm L V) (g : ℕ), 2 ≤ g →
      ∀ (x : Fin g → V), Module.finrank L (Submodule.span L (Set.range x)) ≤ g - 1 →
      ∀ (M : ℝ), (∀ i, p (x i) ≤ M) →
      ∃ α : Fin g → L, (∀ i, α i ∈ B) ∧ α ≠ 0 ∧
        p (∑ i, α i • x i) ≤
          ((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1)) * M) :
    ∃ α : Fin g → R, (∀ i, α i ∈ B) ∧ α ≠ 0 ∧
      hhat (∑ i, α i • y i) ≤
        (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r * M := by
  classical
  have hr0 : r ≠ 0 := by omega
  have hp0 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg r)
  -- The subfield `E` generated by `ι(R)` is dense.
  have hEdense : Dense ((Subfield.closure (Set.range ι) : Subfield L) : Set L) :=
    hdense.mono (by
      rintro _ ⟨z, rfl⟩
      exact div_mem (Subfield.subset_closure ⟨z.1, rfl⟩) (Subfield.subset_closure ⟨z.2, rfl⟩))
  -- The seminorm `p` on `L^g` extending `ν`.
  obtain ⟨p, hp, -⟩ := H31 (Subfield.closure (Set.range ι)) hEdense (h6_nrm ι hhat r y)
    (fun w _ => h6_nrm_nonneg ι hhat r y hnn w)
    (fun w₁ hw₁ w₂ hw₂ => by
      obtain ⟨c₁, α₁, h₁⟩ := h6_common_rep ι (fun i => by simpa using hw₁ i)
      obtain ⟨c₂, α₂, h₂⟩ := h6_common_rep ι (fun i => by simpa using hw₂ i)
      exact h6_nrm_add ι hι hhat r hr y hnn hsub hhom h₁ h₂)
    (fun c hc w hw => by
      obtain ⟨d, a, hd, hda⟩ := h6_mem_closure_rep ι hc
      obtain ⟨c₁, α₁, h₁⟩ := h6_common_rep ι (fun i => by simpa using hw i)
      exact h6_nrm_smul ι hι hhat r hr0 y hnn hhom hd hda h₁)
  have hpι : ∀ α : Fin g → R, p (fun i => ι (α i)) = h6_nu hhat r y α := by
    intro α
    have hrep : h6_IsRep ι (fun i => ι (α i)) 1 α := ⟨one_ne_zero, fun i => by simp⟩
    rw [hp _ (fun i => by
      rw [Pi.basisFun_repr]
      exact Subfield.subset_closure ⟨α i, rfl⟩),
      h6_nrm_eq ι hι hhat r hr0 y hnn hhom hrep, map_one, norm_one, div_one]
  -- `p` vanishes on the relation vector `w = ι ∘ β`.
  have hhat0 : hhat 0 = 0 := by
    simpa [map_zero, norm_zero, zero_pow hr0] using hhom 0 0
  have hw0 : p (fun i => ι (β i)) = 0 := by
    rw [hpι, h6_nu, hrel, hhat0,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hr0))]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
  have hιj : ι (β j) ≠ 0 := h6_iota_ne_zero ι hι hj
  -- The projected basis vectors `xᵢ = eᵢ - tᵢ w`, `t = (ι βⱼ)⁻¹ eⱼ`.
  set w : Fin g → L := fun i => ι (β i) with hw
  set t : Fin g → L := Pi.single j (ι (β j))⁻¹ with ht
  set x : Fin g → Fin g → L := fun i => Pi.basisFun L (Fin g) i - t i • w with hx
  have hpx : ∀ v : Fin g → L, p (∑ i, v i • x i) = p v := by
    intro v
    rw [hx, h6_proj_sum, h6_seminorm_sub_smul_null p hw0]
  have hxrel : ∑ i, w i • x i = 0 := by
    rw [hx, h6_proj_sum]
    have hone : ∑ i, w i * t i = 1 := by
      simp [ht, hw, Pi.single_apply, hιj]
    rw [hone, one_smul, sub_self]
  have hwne : w ≠ 0 := by
    intro h0
    exact hιj (congrFun h0 j)
  have hdim := h6_finrank_span_le x w hwne hxrel
  -- The bounds `p (xᵢ) = ĥ(yᵢ)^{1/r} ≤ M^{1/r}`.
  have hxi : ∀ i, p (x i) ≤ M ^ (r : ℝ)⁻¹ := by
    intro i
    have hei : Pi.basisFun L (Fin g) i = fun k => ι ((Pi.single i (1 : R) : Fin g → R) k) := by
      funext k
      rw [Pi.basisFun_apply]
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki]
    have hsingle : ∑ k, (Pi.single i (1 : R) : Fin g → R) k • y k = y i := by
      simp [Pi.single_apply]
    rw [hx]
    simp only
    rw [h6_seminorm_sub_smul_null p hw0, hei, hpι, h6_nu, hsingle]
    exact Real.rpow_le_rpow (hnn _) (hM i) hp0
  -- The finite subgroup `ι(B)` of `L`.
  have hB0' : (0 : L) ∈ B.image ι := Finset.mem_image.mpr ⟨0, hB0, map_zero ι⟩
  have hBsub' : ∀ a ∈ B.image ι, ∀ b ∈ B.image ι, a - b ∈ B.image ι := by
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨a₀ - b₀, hBsub a₀ ha₀ b₀ hb₀, map_sub ι a₀ b₀⟩
  have hcard' : ((B.image ι).card : ℝ) = X ^ e := by
    rw [Finset.card_image_of_injective B hι]
    exact hcard
  have hsize' : ∀ a ∈ B.image ι, ‖a‖ < Bord * X := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    exact hsize a₀ ha₀
  -- Theorem 3.2.
  obtain ⟨α', hα'B, hα'0, hbound⟩ := H32 (B.image ι) hB0' hBsub' X Bord hX hcard' hBord hsize'
    (Fin g → L) p g hg x hdim (M ^ (r : ℝ)⁻¹) hxi
  choose α hαB hαeq using fun i => Finset.mem_image.mp (hα'B i)
  have hα'eq : α' = fun i => ι (α i) := funext fun i => (hαeq i).symm
  refine ⟨α, hαB, ?_, ?_⟩
  · intro h0
    apply hα'0
    rw [hα'eq, h0]
    funext i
    simp
  · rw [hpx, hα'eq, hpι] at hbound
    have hM0 : 0 ≤ M := le_trans (hnn _) (hM ⟨0, by omega⟩)
    calc hhat (∑ i, α i • y i) = (h6_nu hhat r y α) ^ r := by
          rw [h6_nu, Real.rpow_inv_natCast_pow (hnn _) hr0]
      _ ≤ ((((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) *
            M ^ (r : ℝ)⁻¹) ^ r :=
          pow_le_pow_left₀ (h6_nu_nonneg hhat r y hnn α) hbound r
      _ = (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r * M := by
          rw [mul_pow, Real.rpow_inv_natCast_pow hM0 hr0]

end DrinfeldBoundedHeight
