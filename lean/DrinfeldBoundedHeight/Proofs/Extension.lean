-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extending a seminorm from a dense set of coordinates

Let `L` be a nontrivially normed field, `E ⊆ L` a dense subfield, and `V` an `L`-vector space
with a finite basis `b`. Let `W` be the set of vectors whose coordinates in `b` all lie in `E`.
If a function on `V` is nonnegative, subadditive and absolutely homogeneous (for scalars in `E`)
on `W`, then its restriction to `W` is the restriction of exactly one seminorm on `V`; the values
of the function outside `W` play no role.

In coordinates the function is Lipschitz on the dense set `E^ι ⊆ L^ι`, so it has a Lipschitz
extension to `L^ι`; the seminorm inequalities pass to the closure. Any seminorm on `V` is
Lipschitz in coordinates too, so two seminorms that agree on `W` agree everywhere.
Local compactness of `L` is not used.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

section Extension

variable {L : Type*} [NontriviallyNormedField L] {V : Type*} [AddCommGroup V] [Module L V]
  {ι : Type*} [Fintype ι]

/-- The coordinates of `b.equivFun.symm x` are the entries of `x`. -/
theorem h5_repr_symm (b : Module.Basis ι L V) (x : ι → L) (i : ι) :
    b.repr (b.equivFun.symm x) i = x i := by
  rw [← Module.Basis.equivFun_apply, b.equivFun.apply_symm_apply]

theorem h5_mem_symm (E : Subfield L) (b : Module.Basis ι L V) {x : ι → L}
    (hx : ∀ i, x i ∈ E) : ∀ i, b.repr (b.equivFun.symm x) i ∈ E := fun i => by
  rw [h5_repr_symm]; exact hx i

omit [Fintype ι] in
theorem h5_add_mem (E : Subfield L) (b : Module.Basis ι L V) {v w : V}
    (hv : ∀ i, b.repr v i ∈ E) (hw : ∀ i, b.repr w i ∈ E) : ∀ i, b.repr (v + w) i ∈ E :=
  fun i => by rw [map_add, Finsupp.add_apply]; exact E.add_mem (hv i) (hw i)

omit [Fintype ι] in
theorem h5_sub_mem (E : Subfield L) (b : Module.Basis ι L V) {v w : V}
    (hv : ∀ i, b.repr v i ∈ E) (hw : ∀ i, b.repr w i ∈ E) : ∀ i, b.repr (v - w) i ∈ E :=
  fun i => by rw [map_sub, Finsupp.sub_apply]; exact E.sub_mem (hv i) (hw i)

omit [Fintype ι] in
theorem h5_smul_mem (E : Subfield L) (b : Module.Basis ι L V) {c : L} (hc : c ∈ E) {w : V}
    (hw : ∀ i, b.repr w i ∈ E) : ∀ i, b.repr (c • w) i ∈ E :=
  fun i => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact E.mul_mem hc (hw i)

omit [Fintype ι] in
theorem h5_basis_mem (E : Subfield L) (b : Module.Basis ι L V) (j : ι) :
    ∀ i, b.repr (b j) i ∈ E := by
  classical
  intro i
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact E.one_mem
  · exact E.zero_mem

omit [Fintype ι] in
/-- On `W`, the function is invariant under negation. -/
theorem h5_neg (E : Subfield L) (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w)
    {w : V} (hw : ∀ i, b.repr w i ∈ E) : nrm (-w) = nrm w := by
  have h := hsmul (-1) (E.neg_mem E.one_mem) w hw
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at h

omit [Fintype ι] in
/-- On `W`, the reverse triangle inequality. -/
theorem h5_abs_sub_le (E : Subfield L) (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w)
    {w₁ w₂ : V} (h₁ : ∀ i, b.repr w₁ i ∈ E) (h₂ : ∀ i, b.repr w₂ i ∈ E) :
    |nrm w₁ - nrm w₂| ≤ nrm (w₁ - w₂) := by
  have hs₁ := h5_sub_mem E b h₁ h₂
  have hs₂ := h5_sub_mem E b h₂ h₁
  have a₁ := hadd _ hs₁ w₂ h₂
  have a₂ := hadd _ hs₂ w₁ h₁
  rw [sub_add_cancel] at a₁ a₂
  have hn : nrm (w₂ - w₁) = nrm (w₁ - w₂) := by
    rw [← neg_sub]; exact h5_neg E b nrm hsmul hs₁
  rw [abs_le]; constructor <;> linarith

/-- On `W`, the bound `nrm (∑ zᵢ bᵢ) ≤ ‖z‖ ∑ nrm (bᵢ)` for the sup norm of the coordinates. -/
theorem h5_symm_le (E : Subfield L) (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hnn : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, 0 ≤ nrm w)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w)
    {z : ι → L} (hz : ∀ i, z i ∈ E) :
    nrm (b.equivFun.symm z) ≤ ‖z‖ * ∑ i, nrm (b i) := by
  have h0mem : ∀ i, b.repr (0 : V) i ∈ E := fun i => by
    rw [map_zero, Finsupp.zero_apply]; exact E.zero_mem
  have h0 : nrm 0 = 0 := by
    have h := hsmul 0 E.zero_mem 0 h0mem
    rwa [zero_smul, norm_zero, zero_mul] at h
  rw [b.equivFun_symm_apply]
  calc nrm (∑ i, z i • b i) ≤ ∑ i, nrm (z i • b i) :=
        Finset.le_sum_of_subadditive_on_pred nrm (fun v => ∀ i, b.repr v i ∈ E) h0.le
          (fun x y hx hy => hadd x hx y hy) (fun x y hx hy => h5_add_mem E b hx hy) _
          (fun i _ => h5_smul_mem E b (hz i) (h5_basis_mem E b i))
    _ = ∑ i, ‖z i‖ * nrm (b i) :=
        Finset.sum_congr rfl fun i _ => hsmul _ (hz i) _ (h5_basis_mem E b i)
    _ ≤ ∑ i, ‖z‖ * nrm (b i) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (hnn _ (h5_basis_mem E b i))
    _ = ‖z‖ * ∑ i, nrm (b i) := by rw [Finset.mul_sum]

/-- In coordinates, the function is Lipschitz on `E^ι` with constant `∑ nrm (bᵢ)`. -/
theorem h5_lipschitzOn (E : Subfield L) (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hnn : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, 0 ≤ nrm w)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun x => nrm (b.equivFun.symm x)) {x : ι → L | ∀ i, x i ∈ E} := by
  have hK : 0 ≤ ∑ i, nrm (b i) := Finset.sum_nonneg fun i _ => hnn _ (h5_basis_mem E b i)
  refine ⟨Real.toNNReal (∑ i, nrm (b i)), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hxy : ∀ i, (x - y) i ∈ E := fun i => E.sub_mem (hx i) (hy i)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK]
  calc |nrm (b.equivFun.symm x) - nrm (b.equivFun.symm y)|
      ≤ nrm (b.equivFun.symm x - b.equivFun.symm y) :=
        h5_abs_sub_le E b nrm hadd hsmul (h5_mem_symm E b hx) (h5_mem_symm E b hy)
    _ = nrm (b.equivFun.symm (x - y)) := by rw [map_sub]
    _ ≤ ‖x - y‖ * ∑ i, nrm (b i) := h5_symm_le E b nrm hnn hadd hsmul hxy
    _ = (∑ i, nrm (b i)) * ‖x - y‖ := mul_comm _ _

/-- Any seminorm on `V` is continuous in the coordinates of `b`. -/
theorem h5_continuous_seminorm (b : Module.Basis ι L V) (q : Seminorm L V) :
    Continuous fun x => q (b.equivFun.symm x) := by
  obtain ⟨K, h⟩ := h5_lipschitzOn (⊤ : Subfield L) b q (fun w _ => apply_nonneg q w)
    (fun w₁ _ w₂ _ => map_add_le_add q w₁ w₂) (fun c _ w _ => map_smul_eq_mul q c w)
  have huniv : {x : ι → L | ∀ i, x i ∈ (⊤ : Subfield L)} = Set.univ := by
    ext x; simp
  rw [huniv, lipschitzOnWith_univ] at h
  exact h.continuous

end Extension

/-- Theorem 3.1(1): a function on `V` that is a seminorm on the vectors with coordinates in a
dense subfield `E` extends uniquely to a seminorm on `V`. -/
theorem thm_3_1_i_proof {L : Type*} [NontriviallyNormedField L] [LocallyCompactSpace L]
    (E : Subfield L) (hE : Dense (E : Set L)) {V : Type*} [AddCommGroup V] [Module L V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι L V) (nrm : V → ℝ)
    (hnn : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, 0 ≤ nrm w)
    (hadd : ∀ w₁ ∈ {v : V | ∀ i, b.repr v i ∈ E}, ∀ w₂ ∈ {v : V | ∀ i, b.repr v i ∈ E},
      nrm (w₁ + w₂) ≤ nrm w₁ + nrm w₂)
    (hsmul : ∀ c ∈ E, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, nrm (c • w) = ‖c‖ * nrm w) :
    ∃! p : Seminorm L V, ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, p w = nrm w := by
  set S : Set (ι → L) := {x | ∀ i, x i ∈ E} with hS_def
  have hS : Dense S := by
    have hpi : S = Set.pi Set.univ (fun _ => (E : Set L)) := by
      ext x; simp [S]
    rw [hpi]; exact dense_pi _ fun i _ => hE
  obtain ⟨K, hK⟩ := h5_lipschitzOn E b nrm hnn hadd hsmul
  obtain ⟨G, hGlip, hGeq⟩ := hK.extend_real
  have hGc : Continuous G := hGlip.continuous
  have hGS : ∀ x ∈ S, G x = nrm (b.equivFun.symm x) := fun x hx => (hGeq hx).symm
  have hGadd : ∀ x y, G (x + y) ≤ G x + G y := by
    intro x y
    refine (hS.prod hS).induction
      (P := fun z : (ι → L) × (ι → L) => G (z.1 + z.2) ≤ G z.1 + G z.2) ?_ ?_ (x, y)
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      show G (x + y) ≤ G x + G y
      rw [hGS (x + y) (fun i => E.add_mem (hx i) (hy i)), hGS x hx, hGS y hy, map_add]
      exact hadd _ (h5_mem_symm E b hx) _ (h5_mem_symm E b hy)
    · exact isClosed_le (hGc.comp (continuous_fst.add continuous_snd))
        ((hGc.comp continuous_fst).add (hGc.comp continuous_snd))
  have hGsmul : ∀ (a : L) x, G (a • x) = ‖a‖ * G x := by
    intro a x
    refine (hE.prod hS).induction
      (P := fun z : L × (ι → L) => G (z.1 • z.2) = ‖z.1‖ * G z.2) ?_ ?_ (a, x)
    · rintro ⟨a, x⟩ ⟨ha, hx⟩
      show G (a • x) = ‖a‖ * G x
      rw [hGS (a • x) (fun i => E.mul_mem ha (hx i)), hGS x hx, map_smul]
      exact hsmul a ha _ (h5_mem_symm E b hx)
    · exact isClosed_eq (hGc.comp (continuous_fst.smul continuous_snd))
        ((continuous_norm.comp continuous_fst).mul (hGc.comp continuous_snd))
  let p : Seminorm L V := Seminorm.of (fun v => G (b.equivFun v))
    (fun v w => by
      show G (b.equivFun (v + w)) ≤ G (b.equivFun v) + G (b.equivFun w)
      rw [map_add]; exact hGadd _ _)
    (fun a v => by
      show G (b.equivFun (a • v)) = ‖a‖ * G (b.equivFun v)
      rw [map_smul]; exact hGsmul _ _)
  have hp : ∀ v, p v = G (b.equivFun v) := fun v => rfl
  have hpW : ∀ w ∈ {v : V | ∀ i, b.repr v i ∈ E}, p w = nrm w := by
    intro w hw
    have hwS : b.equivFun w ∈ S := fun i => by
      rw [Module.Basis.equivFun_apply]; exact hw i
    rw [hp, hGS _ hwS, b.equivFun.symm_apply_apply]
  refine ⟨p, hpW, fun q hq => ?_⟩
  have heq : (fun x => q (b.equivFun.symm x)) = G := by
    refine Continuous.ext_on hS (h5_continuous_seminorm b q) hGc fun x hx => ?_
    show q (b.equivFun.symm x) = G x
    rw [hq _ (h5_mem_symm E b hx), hGS x hx]
  ext v
  have h := congrFun heq (b.equivFun v)
  simp only [LinearEquiv.symm_apply_apply] at h
  rw [hp, ← h]

end DrinfeldBoundedHeight
