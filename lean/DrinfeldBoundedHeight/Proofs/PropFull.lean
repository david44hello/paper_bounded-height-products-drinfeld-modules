-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Proofs.Engines
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# From the module estimate to a tube bound

Apply (4.2) at the sum of the coordinate heights of the dependent tuple.
For the perturbation use the ordinary triangle inequality and scalar homogeneity.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

private lemma p_height_sum {R : Type*} [AddCommGroup R] {ι : Type*}
    (h : R → ℝ) (hzero : h 0 = 0) (hadd : ∀ y z, h (y + z) ≤ h y + h z)
    (u : ι → R) (s : Finset ι) : h (∑ i ∈ s, u i) ≤ ∑ i ∈ s, h (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The final step of Proposition 4.1 on an arbitrary module.
The approximation input is (4.2) for the same module and coefficient set. -/
theorem p_prop_4_1_full_core {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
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
    (hsmall : (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r ≤ 1 / (8 * Δ))
    (H42 : ∀ (y : Fin g → Xpt) (β : Fin g → R), β ≠ 0 → ∑ i, β i • y i = 0 →
      ∀ M : ℝ, (∀ i, h (y i) ≤ M) →
        ∃ α : Fin g → R, (∀ i, α i ∈ B) ∧ α ≠ 0 ∧ h (∑ i, α i • y i) ≤
          (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r * M) :
    TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset
      (min (1 / 2) (1 / (8 * Δ * g * (Bord * X) ^ r)))
      (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ))) := by
  have hzero : h 0 = 0 := by
    simpa [zero_pow (Nat.ne_of_gt hr)] using hhom 0 0
  let F (a : Fin g → R) : (Fin g → Xpt) →+ Xpt :=
    AddMonoidHom.mk' (fun P => ∑ i, a i • P i)
      (fun P Q => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])
  let A : Set (Fin g → R) := {a | (∀ i, a i ∈ B) ∧ a ≠ 0}
  have hX0 := zero_lt_one.trans hX
  refine prop_4_1_proof g hg (fun P => ∑ i, h (P i)) weil h curve Hset (F '' A)
    Δ Cmax Cφ ((Bord * X) ^ r) hΔ (by positivity) ?_ hsub hweil ?_ ?_ ?_
  · intro P Q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply, sub_eq_add_neg, ← hneg (Q i)]
    exact hsub _ _
  · rintro _ ⟨a, ⟨ha, hne⟩, rfl⟩
    exact h41 a ha hne
  · intro P hP
    obtain ⟨β, hβ, hβP⟩ := hrel P hP
    have hsum (j : Fin g) : h (P j) ≤ ∑ i, h (P i) :=
      Finset.single_le_sum (fun i _ => hnn (P i)) (Finset.mem_univ j)
    obtain ⟨a, ha, hne, hest⟩ := H42 P β hβ hβP _ hsum
    refine ⟨F a, ⟨a, ⟨ha, hne⟩, rfl⟩, hest.trans ?_⟩
    rw [← one_div_mul_eq_div (8 * Δ)]
    exact mul_le_mul_of_nonneg_right hsmall (Finset.sum_nonneg fun i _ => hnn (P i))
  · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩ P
    refine (p_height_sum h hzero hsub (fun i => a i • P i) Finset.univ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hhom]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsize _ (ha i)).le r)
      (hnn _)

end DrinfeldBoundedHeight
