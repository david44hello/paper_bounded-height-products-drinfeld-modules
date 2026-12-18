-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Proofs.Auerbach
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
Simultaneous approximation by residue digits. A strict comparison of finite cardinalities
produces the coefficient tuple. The bounds hold even for a degenerate seminorm.
-/

@[expose] public section

namespace HeightApprox

open Module

/-- Use the half-open interval with the strict inequality on the left, even
when the target size is an exact power of the residue scale. -/
private lemma p_choose_depth {T ρ : ℝ} (hT : 1 < T) (hρ : 1 < ρ) :
    ∃ N : ℕ, ρ ^ N < T ∧ T ≤ ρ ^ (N + 1) := by
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ioc_zpow (zero_lt_one.trans hT) hρ
  have hn0 : 0 ≤ n := by
    by_contra! h
    exact hT.not_ge (hn'.trans (zpow_le_one_of_nonpos₀ hρ.le (by omega)))
  refine ⟨n.toNat, ?_, ?_⟩
  · rwa [← zpow_natCast, Int.toNat_of_nonneg hn0]
  · rwa [← zpow_natCast, Nat.cast_add, Int.toNat_of_nonneg hn0, Nat.cast_one]

/-- The residue degree cancels before any rounding. This works for every
dimension k below g, including a zero-dimensional quotient. -/
theorem p_box_count {X ρ : ℝ} {Q b e k g : ℕ}
    (hX : 1 < X) (hρ : 1 < ρ) (hg : 2 ≤ g) (hk : k < g)
    (he : 0 < e) (hQ : (Q : ℝ) = ρ ^ e) (hb : (b : ℝ) = X ^ e) :
    ∃ N : ℕ, (Q ^ N) ^ k < b ^ g ∧
      X * (ρ ^ N)⁻¹ ≤ ρ * X ^ (-((g - 1 : ℕ) : ℝ)⁻¹) := by
  let m := g - 1
  have hm : 0 < m := by omega
  have hX0 := zero_lt_one.trans hX
  have hρ0 := zero_lt_one.trans hρ
  let Y := X ^ (m : ℝ)⁻¹
  have hY : 1 ≤ Y := Real.one_le_rpow hX.le (by positivity)
  have hT : 1 < X * Y := hX.trans_le (le_mul_of_one_le_right hX0.le hY)
  obtain ⟨N, hN, hN'⟩ := p_choose_depth hT hρ
  refine ⟨N, ?_, ?_⟩
  · have hpow : (ρ ^ N) ^ k < X ^ g := by
      calc
        _ ≤ (ρ ^ N) ^ m := pow_le_pow_right₀ (one_le_pow₀ hρ.le) (by omega)
        _ < (X * Y) ^ m := pow_lt_pow_left₀ hN (by positivity) hm.ne'
        _ = X ^ g := by
          rw [mul_pow, show Y ^ m = X from Real.rpow_inv_natCast_pow hX0.le hm.ne',
            ← pow_succ, show m + 1 = g by omega]
    have hcast : ((Q : ℝ) ^ N) ^ k < (b : ℝ) ^ g := by
      rw [hQ, hb, pow_right_comm ρ e N, pow_right_comm (ρ ^ N) e k, pow_right_comm X e g]
      exact pow_lt_pow_left₀ hpow (by positivity) he.ne'
    exact_mod_cast hcast
  · rw [Real.rpow_neg hX0.le]
    change X * (ρ ^ N)⁻¹ ≤ ρ * Y⁻¹
    rw [mul_inv_le_iff₀ (pow_pos hρ0 N), mul_right_comm ρ,
      ← pow_succ', ← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le hY)]
    exact hN'

section Partitions

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Q : ℕ} {c : K}

/-- A single system of residue representatives suffices at all precisions.
The next digit is read after subtracting the current representative and scaling. -/
theorem p_refine_digits (hc : 1 < ‖c‖) (rep : Fin Q → K)
    (hrep : ∀ x : K, ‖x‖ ≤ 1 → ∃ i, ‖x - rep i‖ ≤ ‖c‖⁻¹) (N : ℕ) :
    ∃ code : K → Fin (Q ^ N), ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      code x = code y → ‖x - y‖ ≤ (‖c‖ ^ N)⁻¹ := by
  classical
  have hpos := zero_lt_one.trans hc
  obtain ⟨d, _⟩ := hrep 0 (by simp)
  have choice (x : K) : ∃ i, ‖x‖ ≤ 1 → ‖x - rep i‖ ≤ ‖c‖⁻¹ := by
    by_cases hx : ‖x‖ ≤ 1
    · obtain ⟨i, hi⟩ := hrep x hx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨d, fun h => (hx h).elim⟩
  choose digit hd using choice
  let tail (x : K) := c * (x - rep (digit x))
  have ht (x : K) (hx : ‖x‖ ≤ 1) : ‖tail x‖ ≤ 1 := by
    dsimp [tail]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hd x hx) hpos.le).trans (mul_inv_cancel₀ hpos.ne').le
  induction N with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun x y hx hy _ => ?_⟩
    rw [sub_eq_add_neg, pow_zero, inv_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simpa using hy))
  | succ N ih =>
    obtain ⟨code, hcode⟩ := ih
    let pair : (Fin (Q ^ N) × Fin Q) ≃ Fin (Q ^ (N + 1)) :=
      Fintype.equivFinOfCardEq (by simp [pow_succ])
    refine ⟨fun x => pair (code (tail x), digit x), ?_⟩
    intro x y hx hy he
    have hp := pair.injective he
    have he' : digit x = digit y := congrArg Prod.snd hp
    have h := hcode _ _ (ht x hx) (ht y hy) (congrArg Prod.fst hp)
    have heq : tail x - tail y = c * (x - y) := by
      dsimp [tail]
      rw [he', ← mul_sub, sub_sub_sub_cancel_right]
    rw [heq, norm_mul] at h
    rwa [pow_succ, mul_inv_rev, le_inv_mul_iff₀ hpos]

end Partitions

section Approximation

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] {Q N g k : ℕ} {c : K} {X B M : ℝ}

/-- Move a ball of arbitrary radius to the unit ball. One factor of the
scale is lost by rounding. A zero radius is allowed. -/
private lemma p_scale_code (hc : 1 < ‖c‖) (R : ℝ) (hR : 0 ≤ R)
    (code : K → Fin (Q ^ N))
    (hcode : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → code x = code y → ‖x - y‖ ≤ (‖c‖ ^ N)⁻¹) :
    ∃ label : K → Fin (Q ^ N), ∀ x y : K, ‖x‖ ≤ R → ‖y‖ ≤ R →
      label x = label y → ‖x - y‖ ≤ ‖c‖ * R * (‖c‖ ^ N)⁻¹ := by
  rcases hR.eq_or_lt with rfl | hp
  · refine ⟨code, fun x y hx hy _ => ?_⟩
    simp [norm_le_zero_iff.mp hx, norm_le_zero_iff.mp hy]
  obtain ⟨d, hd, hd', _, hdi⟩ := rescale_to_shell hc (inv_pos.mpr hp) (one_ne_zero : (1 : K) ≠ 0)
  rw [smul_eq_mul, mul_one] at hd'
  rw [inv_inv, norm_one, mul_one, mul_comm] at hdi
  have small (x : K) (hx : ‖x‖ ≤ R) : ‖d * x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hd'.le hx (norm_nonneg _) (inv_pos.mpr hp).le).trans
      (inv_mul_cancel₀ hp.ne').le
  refine ⟨fun x => code (d * x), fun x y hx hy he => ?_⟩
  have h := hcode _ _ (small x hx) (small y hy) he
  rw [← mul_sub, norm_mul] at h
  exact ((le_inv_mul_iff₀ (norm_pos_iff.mpr hd)).mpr h).trans
    (mul_le_mul_of_nonneg_right hdi (by positivity))

variable [IsUltrametricDist K]

private lemma p_coord_bound (b : Basis (Fin k) K V) (a : Fin g → K) (x : Fin g → V)
    (hB : 0 ≤ B) (hX : 1 < X) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ B * X)
    (hb : ∀ y j, ‖b.repr y j‖ ≤ ‖c‖ * ‖y‖) (hx : ∀ i, ‖x i‖ ≤ M)
    (j : Fin k) : ‖b.coord j (∑ i, a i • x i)‖ ≤ B * X * (‖c‖ * M) := by
  have hX0 := zero_lt_one.trans hX
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro i _
  rw [map_smul, smul_eq_mul, norm_mul, Basis.coord_apply]
  exact mul_le_mul (ha i)
    ((hb (x i) j).trans (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)

omit [IsUltrametricDist K] in
private lemma p_from_coords (b : Basis (Fin k) K V) (hb : ∀ j, ‖b j‖ ≤ 1)
    (y : V) {R : ℝ} (hR : 0 ≤ R) (hy : ∀ j, ‖b.coord j y‖ ≤ R) :
    ‖y‖ ≤ k * R := by
  have h : ‖b.equivFun y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hy
  have h' := HeightBasis.p_sum_bound b hb (b.equivFun y)
  rw [Basis.equivFun_apply, Basis.sum_repr, Fintype.card_fin] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

/-- Apply the pigeonhole principle to coefficient tuples. Working in the
coefficient field only, we use ultrametricity for the scalar sums. The final
vector sum uses the ordinary triangle inequality. -/
theorem p_collision (b : Basis (Fin k) K V) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hb' : ∀ y j, ‖b.repr y j‖ ≤ ‖c‖ * ‖y‖) (hc : 1 < ‖c‖)
    (hB : 0 ≤ B) (hX : 1 < X) (hM : 0 ≤ M)
    (A : Finset K) (ha : ∀ a ∈ A, ‖a‖ ≤ B * X)
    (hsub : ∀ a ∈ A, ∀ a' ∈ A, a - a' ∈ A)
    (x : Fin g → V) (hx : ∀ i, ‖x i‖ ≤ M)
    (hcard : (Q ^ N) ^ k < A.card ^ g)
    (code : K → Fin (Q ^ N))
    (hcode : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → code u = code v → ‖u - v‖ ≤ (‖c‖ ^ N)⁻¹) :
    ∃ a : Fin g → K, a ≠ 0 ∧ (∀ i, a i ∈ A) ∧
      ‖∑ i, a i • x i‖ ≤ k * (‖c‖ * (B * X * (‖c‖ * M)) * (‖c‖ ^ N)⁻¹) := by
  classical
  have hX0 := zero_lt_one.trans hX
  let R := B * X * (‖c‖ * M)
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨label, hlabel⟩ := p_scale_code hc R hR code hcode
  let total (a : Fin g → A) := ∑ i, (a i : K) • x i
  let key (a : Fin g → A) (j : Fin k) := label (b.coord j (total a))
  have hbound (a : Fin g → A) (j : Fin k) : ‖b.coord j (total a)‖ ≤ R :=
    p_coord_bound b (fun i => a i) x hB hX hM (fun i => ha _ (a i).property) hb' hx j
  have hc' : Fintype.card (Fin k → Fin (Q ^ N)) < Fintype.card (Fin g → A) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hcard
  obtain ⟨a, a', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt key hc'
  refine ⟨fun i => (a i : K) - a' i, ?_, fun i => hsub _ (a i).property _ (a' i).property, ?_⟩
  · intro h
    apply hne
    exact funext fun i => Subtype.ext (sub_eq_zero.mp (congrFun h i))
  · simp only [sub_smul, Finset.sum_sub_distrib]
    refine p_from_coords b hb (total a - total a') (by positivity) ?_
    intro j
    rw [map_sub]
    exact hlabel _ _ (hbound a j) (hbound a' j) (congrFun he j)

end Approximation

end HeightApprox

namespace HeightApprox

private lemma p_simplify_bound {k g N : ℕ} {R X B M : ℝ}
    (hg : 2 ≤ g) (hk : k < g) (hR : 1 < R) (hX : 1 < X)
    (hB : 0 < B) (hM : 0 ≤ M)
    (hr : X * (R ^ N)⁻¹ ≤ R * X ^ (-((g - 1 : ℕ) : ℝ)⁻¹)) :
    (k : ℝ) * (R * (B * X * (R * M)) * (R ^ N)⁻¹) ≤
      ((g : ℝ) - 1) * R ^ 3 * B * X ^ (-1 / ((g : ℝ) - 1)) * M := by
  have hR0 := zero_lt_one.trans hR
  have hX0 := zero_lt_one.trans hX
  have hg1 : 1 ≤ g := by omega
  have hk' : (k : ℝ) ≤ (g : ℝ) - 1 := by
    have : (k : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ g - 1 by omega)
    rwa [Nat.cast_sub hg1, Nat.cast_one] at this
  have hg0 := (Nat.cast_nonneg k).trans hk'
  rw [Nat.cast_sub hg1, Nat.cast_one] at hr
  calc
    _ = (k : ℝ) * (R ^ 2 * B * M) * (X * (R ^ N)⁻¹) := by ring
    _ ≤ ((g : ℝ) - 1) * (R ^ 2 * B * M) * (R * X ^ (-((g : ℝ) - 1)⁻¹)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk' (by positivity)) hr
        (by positivity) (by positivity)
    _ = _ := by rw [neg_div, one_div]; ring

/-- Select residue representatives, then carry out the approximation
on a normed space of any dimension strictly below g. -/
private lemma p_dirichlet_normed {K V : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [LocallyCompactSpace K] [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    {c : K} (hc : 1 < ‖c‖) {Q e g : ℕ} (he : 0 < e) (hQ : (Q : ℝ) = ‖c‖ ^ e)
    (hres : ∃ reps : Finset K, reps.card = Q ∧
      ∀ x : K, ‖x‖ ≤ 1 → ∃ r ∈ reps, ‖x - r‖ ≤ ‖c‖⁻¹)
    (A : Finset K) (hsub : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ A)
    {X B M : ℝ} (hX : 1 < X) (hcard : (A.card : ℝ) = X ^ e) (hB : 0 < B)
    (hsize : ∀ a ∈ A, ‖a‖ < B * X) (hg : 2 ≤ g) (x : Fin g → V)
    (hdim : Module.finrank K V < g) (hx : ∀ i, ‖x i‖ ≤ M) :
    ∃ a : Fin g → K, (∀ i, a i ∈ A) ∧ a ≠ 0 ∧
      ‖∑ i, a i • x i‖ ≤ ((g : ℝ) - 1) * ‖c‖ ^ 3 * B * X ^ (-1 / ((g : ℝ) - 1)) * M := by
  have hM := (norm_nonneg _).trans (hx ⟨0, by omega⟩)
  obtain ⟨N, hcount, hr⟩ := p_box_count hX hc hg hdim he hQ hcard
  obtain ⟨reps, hlen, hcover⟩ := hres
  let f : reps ≃ Fin Q := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hlen])
  have hrep (z : K) (hz : ‖z‖ ≤ 1) : ∃ i, ‖z - (f.symm i : K)‖ ≤ ‖c‖⁻¹ := by
    obtain ⟨r, hr', hrz⟩ := hcover z hz
    exact ⟨f ⟨r, hr'⟩, by rw [f.symm_apply_apply]; exact hrz⟩
  obtain ⟨code, hcode⟩ := p_refine_digits hc (fun i => f.symm i) hrep N
  obtain ⟨b, hb, hb'⟩ := HeightBasis.p_exists_controlled (Module.finBasis K V) hc
  obtain ⟨a, hne, ha, h⟩ := p_collision b hb hb' hc hB.le hX hM A (fun y hy => (hsize y hy).le)
    hsub x hx hcount code hcode
  exact ⟨a, ha, hne, h.trans (p_simplify_bound hg hdim hc hX hB hM hr)⟩

end HeightApprox

namespace DrinfeldBoundedHeight

/-- Theorem 3.2. Restrict to the span of the given vectors, then pass to the
separation quotient. Its norm recovers the original seminorm on every sum. -/
theorem thm_3_2_proof {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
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
  clear hdisc hB0
  let _ : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace L V := ⟨fun a v => (p.smul' a v).le⟩
  let W := Submodule.span L (Set.range x)
  let y : Fin g → W := fun i => ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  have : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range x)
  let _ : NormedSpace L W := Submodule.normedSpace W
  let G : NormedAddCommGroup (SeparationQuotient W) := inferInstance
  let F : @NormedSpace L (SeparationQuotient W) _ G.toSeminormedAddCommGroup :=
    SeparationQuotient.instNormedSpace
  let q := (SeparationQuotient.mkCLM L W).toLinearMap
  have hdim' : Module.finrank L (SeparationQuotient W) < g := by
    have hle : Module.finrank L (SeparationQuotient W) ≤ Module.finrank L W :=
      LinearMap.finrank_le_finrank_of_surjective (f := q) SeparationQuotient.surjective_mk
    exact hle.trans_lt (hdim.trans_lt (by omega))
  have hc : 1 < ‖ϖ⁻¹‖ := by rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hϖ, hϖ1⟩
  obtain ⟨a, ha, hne, hb⟩ := @HeightApprox.p_dirichlet_normed L (SeparationQuotient W)
    _ _ _ G F _ ϖ⁻¹ hc Q e g he (by rwa [norm_inv]) (by rwa [norm_inv, inv_inv])
    B hBsub X Bord M hX hcard hBord hsize hg (fun i => q (y i)) hdim' (fun i => hM i)
  refine ⟨a, ha, hne, ?_⟩
  have hsum : ‖∑ i, a i • q (y i)‖ = p (∑ i, a i • x i) := by
    simp only [← map_smul, ← map_sum]
    change p (↑(∑ i, a i • y i) : V) = _
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, y]
  rwa [hsum, norm_inv] at hb

end DrinfeldBoundedHeight
