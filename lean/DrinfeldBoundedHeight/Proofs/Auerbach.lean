-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Group.Matrix

/-!
Maximization of the determinant on the closed unit ball. We only need one
scalar with norm greater than one, and no ultrametric hypothesis on vectors.
-/

@[expose] public section

namespace HeightBasis

open Module Metric

variable {K V ι : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] {c : K}

private lemma p_scaled_basis (e : Basis ι K V) (hc : 1 < ‖c‖) :
    ∃ b : Basis ι K V, ∀ i, ‖b i‖ ≤ 1 := by
  choose d hd hsmall _ _ using fun i => rescale_to_shell hc one_pos (e.ne_zero i)
  let w : ι → Kˣ := fun i => Units.mk0 (d i) (hd i)
  refine ⟨e.unitsSMul w, fun i => ?_⟩
  rw [Basis.unitsSMul_apply]
  exact (hsmall i).le

/-- Coordinates bounded on the unit ball grow at most by the scale factor on
the whole space, even when there is no scalar giving exact unit normalization. -/
private lemma p_coord_estimate (b : Basis ι K V) (hc : 1 < ‖c‖)
    (hs : ∀ y : V, ‖y‖ ≤ 1 → ∀ i, ‖b.repr y i‖ ≤ 1) (x : V) (i : ι) :
    ‖b.repr x i‖ ≤ ‖c‖ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨d, hd, hdx, _, hinv⟩ := rescale_to_shell hc one_pos hx
  have h := hs _ hdx.le i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul] at h
  have hdpos := norm_pos_iff.mpr hd
  calc
    _ ≤ ‖d‖⁻¹ := by
      apply le_of_mul_le_mul_left _ hdpos
      rwa [mul_inv_cancel₀ hdpos.ne']
    _ ≤ _ := by simpa using hinv

variable [Fintype ι] [LocallyCompactSpace K]

/-- An Auerbach-type basis with the estimate on each coordinate. -/
theorem p_exists_controlled (e : Basis ι K V) (hc : 1 < ‖c‖) :
    ∃ b : Basis ι K V, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x i, ‖b.repr x i‖ ≤ ‖c‖ * ‖x‖ := by
  classical
  have : ProperSpace K := .of_locallyCompactSpace K
  have : FiniteDimensional K V := Module.Finite.of_basis e
  have : ProperSpace V := FiniteDimensional.proper K V
  let U : Set (ι → V) := {v | ∀ i, ‖v i‖ ≤ 1}
  have hU : IsCompact U := by
    have heq : U = {v : ι → V | ∀ i, v i ∈ closedBall (0 : V) 1} := by
      simp only [U, mem_closedBall_zero_iff]
    rw [heq]
    exact isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hcont : Continuous (fun v => ‖e.det v‖) :=
    e.continuous_toMatrix.matrix_det.norm
  obtain ⟨w, hw⟩ := p_scaled_basis e hc
  obtain ⟨v, hv, hmax⟩ := hU.exists_isMaxOn ⟨w, hw⟩ hcont.continuousOn
  have hd : 0 < ‖e.det v‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (e.isUnit_det w).ne_zero) (hmax (show ⇑w ∈ U from hw))
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hd))
  let b := Basis.mk hli hsp.ge
  refine ⟨b, ?_, p_coord_estimate b hc ?_⟩
  · simpa only [b, Basis.coe_mk] using (show ∀ i, ‖v i‖ ≤ 1 from hv)
  intro y hy i
  have hup : Function.update v i y ∈ U := by
    intro j
    by_cases hj : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hv j
  have hdet := LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) y
  rw [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply, MultilinearMap.toLinearMap_apply] at hdet
  apply (mul_le_iff_le_one_right hd).mp
  rw [← norm_mul, hdet]
  exact hmax hup

omit [LocallyCompactSpace K] in
/-- The upper bound uses the ordinary triangle inequality. -/
theorem p_sum_bound (b : Basis ι K V) (hb : ∀ i, ‖b i‖ ≤ 1) (a : ι → K) :
    ‖∑ i, a i • b i‖ ≤ Fintype.card ι * ‖a‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset ι), ‖a i • b i‖ ≤ ‖a‖ := by
    intro i _
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans (norm_le_pi_norm a i)
  simpa only [nsmul_eq_mul, Finset.card_univ] using Finset.sum_le_card_nsmul _ _ _ h

/-- Two-sided bounds in the maximum norm of the coefficient tuple. -/
theorem p_auerbach (e : Basis ι K V) (hc : 1 < ‖c‖) :
    ∃ b : Basis ι K V, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ a : ι → K,
      ‖c‖⁻¹ * ‖a‖ ≤ ‖∑ i, a i • b i‖ ∧ ‖∑ i, a i • b i‖ ≤ Fintype.card ι * ‖a‖ := by
  obtain ⟨b, hb, hrep⟩ := p_exists_controlled e hc
  refine ⟨b, hb, fun a => ⟨?_, p_sum_bound b hb a⟩⟩
  rw [inv_mul_le_iff₀ (lt_trans zero_lt_one hc), pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  have h := hrep (∑ j, a j • b j) i
  rwa [b.repr_sum_self a] at h

end HeightBasis

namespace DrinfeldBoundedHeight

/-- Theorem 3.1(3). A uniformizer suffices for the scale estimate. -/
theorem thm_3_1_iii_proof {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] (ϖ : L) (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n)
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (p : Seminorm L V) (hdef : ∀ v, p v = 0 → v = 0) (hk : 1 ≤ Module.finrank L V) :
    ∃ e : Module.Basis (Fin (Module.finrank L V)) L V, (∀ j, p (e j) ≤ 1) ∧
      ∀ c : Fin (Module.finrank L V) → L,
        (∀ j, ‖ϖ‖ * ‖c j‖ ≤ p (∑ i, c i • e i)) ∧
          ∀ M : ℝ, (∀ i, ‖c i‖ ≤ M) → p (∑ i, c i • e i) ≤ Module.finrank L V * M := by
  clear hdisc
  let _ : NormedAddCommGroup V := (AddGroupNorm.mk p.toAddGroupSeminorm hdef).toNormedAddCommGroup
  let _ : NormedSpace L V := ⟨fun a v => (p.smul' a v).le⟩
  have hc : 1 < ‖ϖ⁻¹‖ := by rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hϖ, hϖ1⟩
  obtain ⟨b, hb, h⟩ := HeightBasis.p_auerbach (Module.finBasis L V) hc
  refine ⟨b, hb, fun c => ⟨fun j => ?_, fun M hM => ?_⟩⟩
  · have hlow := (h c).1
    rw [norm_inv, inv_inv] at hlow
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm c j) (norm_nonneg ϖ)).trans hlow
  · have hm := (norm_nonneg _).trans (hM ⟨0, hk⟩)
    have hu := (h c).2
    rw [Fintype.card_fin] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hm).mpr hM)
      (Nat.cast_nonneg _))

end DrinfeldBoundedHeight
