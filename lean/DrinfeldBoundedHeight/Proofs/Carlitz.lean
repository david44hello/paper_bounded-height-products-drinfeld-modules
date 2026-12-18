-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Topology.Defs.Filter

/-!
# Denis's formula on the Carlitz tensor power and the subspaces `H_k`

For the action `Φ(t)(x) = (t I_d + N) x + U_{d,1} x^{(1)}` on `R^d`, where `σ` is any ring
endomorphism of the commutative ring `R` acting coordinatewise, this file proves:

* `Φ(t)^d (x) = (t I_d + N)^d x + B_1 x^{(1)}`, with Denis's matrix `B_1`, and `B_1` is lower
  unitriangular, so its determinant is `1`;
* in characteristic `p`: `(t I_p + N)^p = t^p I_p`, hence `Φ(t)^p (x) = t^p x + B_1 x^{(1)}`;
* the coordinate subspace `H_k` (`1 ≤ k < d`) is not invariant under `Φ(t)`, while in
  characteristic `p` every `H_k` is invariant under `Φ(t)^p`.

The key facts are entry formulas for powers of `s I + N`: they vanish above the `j`-th
superdiagonal and equal `1` on it, and `U_{d,1} M U_{d,1} = M_{1,d} U_{d,1}`.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

section Aux

variable {R : Type*} [CommRing R]

/-- Entries of `s I + N`. -/
theorem h3_T_apply (s : R) {d : ℕ} (l k : Fin d) :
    (s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d : Matrix (Fin d) (Fin d) R) l k =
      (if l = k then s else 0) + (if (k : ℕ) = l + 1 then 1 else 0) := by
  simp [nilJordan, one_apply]

/-- Powers of `s I + N` vanish above the `j`-th superdiagonal and equal `1` on it. -/
theorem h3_band (s : R) {d : ℕ} (j : ℕ) (i k : Fin d) :
    ((i : ℕ) + j < k →
        ((s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j : Matrix (Fin d) (Fin d) R) i k =
          0) ∧
      ((i : ℕ) + j = k →
        ((s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j : Matrix (Fin d) (Fin d) R) i k =
          1) := by
  induction j generalizing k with
  | zero =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hne : i ≠ k := by
        intro e
        subst e
        omega
      simp [one_apply, hne]
    · have heq : i = k := Fin.ext (by omega)
      simp [heq]
  | succ j ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [pow_succ, mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (i : ℕ) + j < l
      · rw [(ih l).1 hl, zero_mul]
      · have hlk : l ≠ k := by
          intro e
          subst e
          omega
        rw [h3_T_apply, ite_eq_right hlk, ite_eq_right (by omega), add_zero, mul_zero]
    · have hlt : (i : ℕ) + j < d := by omega
      rw [pow_succ, mul_apply, Finset.sum_eq_single ⟨(i : ℕ) + j, hlt⟩]
      · have hlk : (⟨(i : ℕ) + j, hlt⟩ : Fin d) ≠ k := by
          intro e
          rw [Fin.ext_iff] at e
          simp at e
          omega
        rw [(ih _).2 rfl, h3_T_apply, ite_eq_right hlk, ite_eq_left (by simp; omega)]
        simp
      · intro l _ hl
        by_cases hl' : (i : ℕ) + j < l
        · rw [(ih l).1 hl', zero_mul]
        · have hlt' : (l : ℕ) < i + j := by
            rcases Nat.lt_or_ge (l : ℕ) (i + j) with h1 | h1
            · exact h1
            · exact absurd (Fin.ext (by simp; omega)) hl
          have hlk : l ≠ k := by
            intro e
            subst e
            omega
          rw [h3_T_apply, ite_eq_right hlk, ite_eq_right (by omega), add_zero, mul_zero]
      · simp

/-- Entries of powers of `N`. -/
theorem h3_nil_pow_apply {d : ℕ} (a : ℕ) (i k : Fin d) :
    ((nilJordan d : Matrix (Fin d) (Fin d) R) ^ a) i k = if (k : ℕ) = i + a then 1 else 0 := by
  induction a generalizing k with
  | zero =>
    simp [one_apply, Fin.ext_iff, eq_comm]
  | succ a ih =>
    rw [pow_succ, mul_apply]
    by_cases h : (i : ℕ) + a < d
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + a, h⟩]
      · rw [ih, ite_eq_left rfl, one_mul, show (i : ℕ) + (a + 1) = (i : ℕ) + a + 1 by omega]
        simp [nilJordan]
      · intro l _ hl
        rw [ih, ite_eq_right (fun e => hl (Fin.ext e)), zero_mul]
      · simp
    · have hk := k.isLt
      rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl := l.isLt
      rw [ih, ite_eq_right (by omega), zero_mul]

/-- Right multiplication by `U_{d,1}` moves the last column to the first. -/
theorem h3_mul_corner_apply {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) R) (i l : Fin d) :
    (A * cornerUnit d : Matrix (Fin d) (Fin d) R) i l = if (l : ℕ) = 0 then A i ⟨d - 1, by omega⟩ else 0 := by
  rw [mul_apply]
  split_ifs with hl
  · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · simp [cornerUnit, hl]
      omega
    · intro m _ hm
      have : ¬ ((m : ℕ) + 1 = d) := by
        intro e
        exact hm (Fin.ext (by simp; omega))
      simp [cornerUnit, this]
    · simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    simp [cornerUnit, hl]

/-- Left multiplication by `U_{d,1}` moves the first row to the last. -/
theorem h3_corner_mul_apply {d : ℕ} (hd : 0 < d) (B : Matrix (Fin d) (Fin d) R) (i k : Fin d) :
    (cornerUnit d * B : Matrix (Fin d) (Fin d) R) i k = if (i : ℕ) + 1 = d then B ⟨0, hd⟩ k else 0 := by
  rw [mul_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [cornerUnit, hi]
    · intro m _ hm
      have : ¬ ((m : ℕ) = 0) := fun e => hm (Fin.ext e)
      simp [cornerUnit, this]
    · simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    simp [cornerUnit, hi]

/-- Entries of `A U_{d,1} B`. -/
theorem h3_mul_corner_mul_apply {d : ℕ} (hd : 0 < d) (A B : Matrix (Fin d) (Fin d) R)
    (i k : Fin d) :
    (A * cornerUnit d * B : Matrix (Fin d) (Fin d) R) i k = A i ⟨d - 1, by omega⟩ * B ⟨0, hd⟩ k := by
  rw [mul_apply, Finset.sum_eq_single ⟨0, hd⟩]
  · rw [h3_mul_corner_apply hd]
    simp
  · intro l _ hl
    have : ¬ ((l : ℕ) = 0) := fun e => hl (Fin.ext e)
    rw [h3_mul_corner_apply hd, ite_eq_right this, zero_mul]
  · simp

/-- `U_{d,1} (s I + N)^j U_{d,1} = 0` when `j + 2 ≤ d`. -/
theorem h3_corner_pow_corner (s : R) {d j : ℕ} (hj : j + 2 ≤ d) :
    cornerUnit d * (s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d = 0 := by
  ext i k
  have hd : 0 < d := by omega
  rw [h3_mul_corner_apply hd, h3_corner_mul_apply hd]
  split_ifs
  · exact (h3_band s j _ _).1 (by simp; omega)
  · rfl
  · rfl

/-- `σ` applied entrywise to `s I + N` gives `σ(s) I + N`. -/
theorem h3_map_T (σ : R →+* R) (s : R) (d : ℕ) :
    (s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d).map σ =
      σ s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d := by
  ext i k
  rw [map_apply, h3_T_apply, h3_T_apply]
  split_ifs <;> simp

/-- `σ` applied entrywise to `(s I + N)^n` gives `(σ(s) I + N)^n`. -/
theorem h3_map_T_pow (σ : R →+* R) (s : R) (d n : ℕ) :
    ((s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ n).map σ =
      (σ s • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ n := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, h3_map_T]

/-- `σ` fixes `U_{d,1}` entrywise. -/
theorem h3_map_corner (σ : R →+* R) (d : ℕ) : (cornerUnit d : Matrix (Fin d) (Fin d) R).map σ =
    cornerUnit d := by
  ext i k
  simp only [map_apply, cornerUnit]
  split_ifs <;> simp

/-- The partial sums `B_n = ∑_{j<n} T_0^j U T_1^{n-1-j}` satisfy `U B_n = 0` for `n < d`. -/
theorem h3_corner_mul_partial (σ : R →+* R) (t : R) {d n : ℕ} (hn : n + 1 ≤ d) :
    cornerUnit d * (∑ j ∈ Finset.range n,
      (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d *
        (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ (n - 1 - j)) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← mul_assoc, ← mul_assoc, h3_corner_pow_corner t (by omega), zero_mul]

/-- The recursion `B_{n+1} = T_0 B_n + U T_1^n`. -/
theorem h3_partial_succ (σ : R →+* R) (t : R) (d n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d *
        (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ (n + 1 - 1 - j)) =
      (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) *
        (∑ j ∈ Finset.range n,
          (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d *
            (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ (n - 1 - j)) +
        cornerUnit d * (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ n := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
    simp only [mul_assoc]
  · simp

/-- Iterating `Φ(t)` `n ≤ d` times: `Φ(t)^n (x) = T_0^n x + B_n x^{(1)}`. -/
theorem h3_iterate (σ : R →+* R) (t : R) (d : ℕ) (x : Fin d → R) (n : ℕ) (hn : n ≤ d) :
    (carlitzT σ t d)^[n] x =
      ((t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ n) *ᵥ x +
        (∑ j ∈ Finset.range n,
          (t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ j * cornerUnit d *
            (σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ (n - 1 - j)) *ᵥ
          (fun i => σ (x i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), h3_partial_succ, carlitzT]
    set T₀ := t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d with hT₀
    set T₁ := σ t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d with hT₁
    set B := ∑ j ∈ Finset.range n, T₀ ^ j * cornerUnit d * T₁ ^ (n - 1 - j) with hB
    have hT₀n : (T₀ ^ n).map σ = T₁ ^ n := h3_map_T_pow σ t d n
    have hσ : (fun i => σ ((T₀ ^ n *ᵥ x + B *ᵥ (fun i => σ (x i))) i)) =
        T₁ ^ n *ᵥ (fun i => σ (x i)) + B.map σ *ᵥ (fun i => σ (σ (x i))) := by
      funext i
      rw [Pi.add_apply, map_add, RingHom.map_mulVec, RingHom.map_mulVec, hT₀n]
      rfl
    have hUB0 : cornerUnit d * B = 0 := h3_corner_mul_partial σ t (by omega)
    have hUB : cornerUnit d * B.map σ = 0 := by
      calc cornerUnit d * B.map σ = (cornerUnit d * B).map σ := by
            rw [Matrix.map_mul, h3_map_corner]
        _ = 0 := by
            rw [hUB0]
            ext i k
            simp
    rw [hσ]
    simp only [mulVec_add, mulVec_mulVec, hUB, zero_mulVec, add_zero]
    rw [← pow_succ', add_mulVec, add_assoc]

end Aux

/-- Proposition 5.2: `Φ(t^d) = (t I_d + N)^d + B_1 τ` on `C^{⊗d}`. -/
theorem prop_5_2_proof {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) (x : Fin d → R) :
    (carlitzT σ t d)^[d] x =
      ((t • (1 : Matrix (Fin d) (Fin d) R) + nilJordan d) ^ d) *ᵥ x +
        denisB1 σ t d *ᵥ (fun i => σ (x i)) :=
  h3_iterate σ t d x d le_rfl

/-- Proposition 5.2: the matrix `B_1` is lower unitriangular, hence has determinant `1`. -/
theorem prop_5_2_B1_proof {R : Type*} [CommRing R] (σ : R →+* R) (t : R) (d : ℕ) :
    (∀ i k : Fin d, (i : ℕ) < k → denisB1 σ t d i k = 0) ∧ (∀ i, denisB1 σ t d i i = 1) ∧
      (denisB1 σ t d).det = 1 := by
  have hlow : ∀ i k : Fin d, (i : ℕ) < k → denisB1 σ t d i k = 0 := by
    intro i k hik
    have hd : 0 < d := by omega
    rw [denisB1, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h3_mul_corner_mul_apply hd]
    by_cases h : (i : ℕ) + j < d - 1
    · rw [(h3_band t j _ _).1 (by simpa using h), zero_mul]
    · rw [(h3_band (σ t) (d - 1 - j) _ _).1 (by simp; omega), mul_zero]
  have hdiag : ∀ i, denisB1 σ t d i i = 1 := by
    intro i
    have hd : 0 < d := Fin.pos i
    rw [denisB1, Matrix.sum_apply, Finset.sum_eq_single (d - 1 - (i : ℕ))]
    · rw [h3_mul_corner_mul_apply hd, (h3_band t _ _ _).2 (by simp; omega),
        (h3_band (σ t) _ _ _).2 (by simp; omega), one_mul]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [h3_mul_corner_mul_apply hd]
      by_cases h : (i : ℕ) + j < d - 1
      · rw [(h3_band t j _ _).1 (by simpa using h), zero_mul]
      · rw [(h3_band (σ t) (d - 1 - j) _ _).1 (by simp; omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  refine ⟨hlow, hdiag, ?_⟩
  rw [det_of_isLowerTriangular _ (fun i k hik => hlow i k hik)]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- Theorem 1.6(2): in characteristic `p`, `(t I_p + N)^p = t^p I_p`. -/
theorem thm_1_6_ii_frobenius_proof {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t : R) :
    (t • (1 : Matrix (Fin p) (Fin p) R) + nilJordan p) ^ p = t ^ p • (1 : Matrix (Fin p) (Fin p) R) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc : Commute (t • (1 : Matrix (Fin p) (Fin p) R)) (nilJordan p) :=
    (Commute.one_left _).smul_left t
  rw [add_pow_char_of_commute p hc, smul_pow, one_pow]
  have hN : (nilJordan p : Matrix (Fin p) (Fin p) R) ^ p = 0 := by
    ext i k
    rw [h3_nil_pow_apply, ite_eq_right (by omega)]
    rfl
  rw [hN, add_zero]

/-- Theorem 1.6(2): in characteristic `p`, `Φ(t^p) = t^p I_p + B_1 τ` on `C^{⊗p}`. -/
theorem thm_1_6_ii_tp_proof {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (x : Fin p → R) :
    (carlitzT σ t p)^[p] x = t ^ p • x + denisB1 σ t p *ᵥ (fun i => σ (x i)) := by
  rw [prop_5_2_proof, thm_1_6_ii_frobenius_proof, smul_mulVec, one_mulVec]

/-- Theorem 1.6(2): for `1 ≤ k < d`, the subspace `H_k` is not invariant under `Φ(t)`. -/
theorem thm_1_6_ii_not_stable_proof {R : Type*} [CommRing R] [Nontrivial R] (σ : R →+* R)
    (t : R) (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) :
    ∃ x ∈ coordSubspace (R := R) d k, carlitzT σ t d x ∉ coordSubspace (R := R) d k := by
  refine ⟨Pi.single ⟨k, hkd⟩ 1, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ ⟨k, hkd⟩ := by
      intro e
      rw [Fin.ext_iff] at e
      simp at e
      omega
    simp [hne]
  · intro hmem
    have h := hmem ⟨k - 1, by omega⟩ (by simp; omega)
    have hσ : (fun i => σ ((Pi.single ⟨k, hkd⟩ (1 : R) : Fin d → R) i)) =
        Pi.single ⟨k, hkd⟩ 1 := by
      funext i
      by_cases hi : i = ⟨k, hkd⟩
      · subst hi
        simp
      · simp [hi]
    rw [carlitzT, hσ, Pi.add_apply, mulVec_single_one, mulVec_single_one, col_apply, col_apply,
      h3_T_apply] at h
    have hne : (⟨k - 1, by omega⟩ : Fin d) ≠ ⟨k, hkd⟩ := by
      intro e
      rw [Fin.ext_iff] at e
      simp at e
      omega
    rw [ite_eq_right hne, ite_eq_left (by simp; omega)] at h
    simp [cornerUnit, show k ≠ 0 by omega] at h

/-- Theorem 1.6(2): in characteristic `p`, the subspace `H_k` is invariant under `Φ(t^p)`. -/
theorem thm_1_6_ii_stable_proof {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (t : R) (k : ℕ) :
    ∀ x ∈ coordSubspace (R := R) p k, (carlitzT σ t p)^[p] x ∈ coordSubspace (R := R) p k := by
  intro x hx i hi
  rw [thm_1_6_ii_tp_proof, Pi.add_apply, Pi.smul_apply, hx i hi, smul_zero, zero_add, mulVec,
    dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : (i : ℕ) < j
  · rw [(prop_5_2_B1_proof σ t p).1 i j hij, zero_mul]
  · rw [hx j (by omega), map_zero, mul_zero]

end DrinfeldBoundedHeight
