-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The elementary deductions

This file proves the steps of the argument that reduce to inequalities between real numbers or
to linear algebra:

* the canonical-height norm `ĥ^{1/r}` satisfies the triangle inequality and scales correctly
  (Proposition 2.2(4));
* the height lower bound on a curve, and the local elimination step (Proposition 2.5);
* the nullspace of a seminorm is a subspace, and the seminorm descends to a norm on the quotient
  (Theorem 3.1(2));
* the tube bound for one isogeny class, for `g ≥ 2` and for `g = 1` (Proposition 4.1);
* the reduction of the tube bound to the isogeny classes (Section 4.2);
* the bounded height statement from the tube bound (Theorem 1.1 from Theorem 1.2).
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

/-! ## Proposition 2.2(4): the canonical-height norm -/

theorem prop_2_2_iv_proof {X : Type*} [AddCommGroup X] (hhat : X → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hnn : ∀ x, 0 ≤ hhat x) (hsub : ∀ x y, hhat (x + y) ≤ hhat x + hhat y)
    (hneg : ∀ x, hhat (-x) = hhat x) :
    (∀ x y, hhat (x + y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ x y, hhat (x - y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r)) ∧
      (∀ (α : X → X) (N : ℝ), 0 ≤ N → (∀ x, hhat (α x) = N ^ r * hhat x) →
        ∀ x, hhat (α x) ^ (1 / r) = N * hhat x ^ (1 / r)) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hp0 : (0 : ℝ) ≤ 1 / r := by positivity
  have hp1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hadd : ∀ x y, hhat (x + y) ^ (1 / r) ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r) := by
    intro x y
    calc hhat (x + y) ^ (1 / r) ≤ (hhat x + hhat y) ^ (1 / r) :=
          Real.rpow_le_rpow (hnn _) (hsub x y) hp0
      _ ≤ hhat x ^ (1 / r) + hhat y ^ (1 / r) :=
          Real.rpow_add_le_add_rpow (hnn x) (hnn y) hp0 hp1
  refine ⟨hadd, ?_, ?_⟩
  · intro x y
    rw [sub_eq_add_neg, ← hneg y]
    exact hadd x (-y)
  · intro α N hN hα x
    rw [hα x, Real.mul_rpow (Real.rpow_nonneg hN r) (hnn x), one_div,
      Real.rpow_rpow_inv hN hr0.ne']

/-! ## Proposition 2.5: the height lower bound on a curve -/

theorem prop_2_5_proof {Pt : Type*} (Δ d₁ m n : ℕ) (hΔ : 1 ≤ Δ) (hd₁ : 1 ≤ d₁) (hn : 1 ≤ n)
    (hmn : 2 * m ≤ n * d₁) (hf hD0 : Pt → ℝ) (cRR c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hRR : ∀ P, -cRR ≤ (n : ℝ) * Δ * hf P - ((n : ℝ) * d₁ - m) * hD0 P)
    (hample : ∀ P, -c₀ ≤ hD0 P) :
    ∀ P, (d₁ : ℝ) / (2 * Δ) * hD0 P - (cRR / (n * Δ) + d₁ * c₀ / (2 * Δ)) ≤ hf P := by
  intro P
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmnr : 2 * (m : ℝ) ≤ n * d₁ := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := hRR P
  have h2 : 0 ≤ hD0 P + c₀ := by linarith [hample P]
  have key : (d₁ : ℝ) / (2 * Δ) * hD0 P - (cRR / (n * Δ) + d₁ * c₀ / (2 * Δ)) =
      ((n : ℝ) * d₁ * hD0 P - 2 * cRR - n * d₁ * c₀) / (2 * (n * Δ)) := by
    field_simp
    ring
  rw [key, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmnr) h2, mul_nonneg hm0 hc₀]

theorem prop_2_5_elim_proof (N : ℕ) (hN : 1 ≤ N) (W Z C : ℝ) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hC : 1 ≤ C) (h : W ^ N ≤ C * Z * max Z W ^ (N - 1)) : W ≤ C * Z := by
  rcases le_or_gt W Z with hWZ | hWZ
  · calc W ≤ Z := hWZ
      _ = 1 * Z := (one_mul Z).symm
      _ ≤ C * Z := mul_le_mul_of_nonneg_right hC hZ
  · have hWpos : 0 < W := lt_of_le_of_lt hZ hWZ
    rw [max_eq_right hWZ.le] at h
    have hpow : 0 < W ^ (N - 1) := pow_pos hWpos _
    have hsplit : W ^ N = W * W ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hsplit] at h
    exact le_of_mul_le_mul_right h hpow

/-! ## Theorem 3.1(2): the kernel of a seminorm and the quotient norm -/

section Kernel

variable {L : Type*} [NormedField L] {V : Type*} [AddCommGroup V] [Module L V]

/-- The nullspace `{v | p v = 0}` of a seminorm, as a subspace. -/
def h2_nullSubmodule (p : Seminorm L V) : Submodule L V where
  carrier := {v | p v = 0}
  zero_mem' := map_zero p
  add_mem' := by
    intro a b ha hb
    change p a = 0 at ha
    change p b = 0 at hb
    change p (a + b) = 0
    exact le_antisymm ((map_add_le_add p a b).trans (by rw [ha, hb, add_zero]))
      (apply_nonneg p _)
  smul_mem' := by
    intro c v hv
    change p v = 0 at hv
    change p (c • v) = 0
    rw [map_smul_eq_mul, hv, mul_zero]

theorem h2_eq_of_sub_mem (p : Seminorm L V) {a b : V} (h : a - b ∈ h2_nullSubmodule p) :
    p a = p b := by
  have h0 : p (a - b) = 0 := h
  have habs := abs_sub_map_le_sub p a b
  rw [h0] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- The seminorm `p`, as a function on the quotient by its nullspace. -/
def h2_quotFun (p : Seminorm L V) : V ⧸ h2_nullSubmodule p → ℝ :=
  fun w => Quotient.liftOn' w p
    (fun _ _ hab => h2_eq_of_sub_mem p ((Submodule.quotientRel_def _).mp hab))

theorem h2_quotFun_mk (p : Seminorm L V) (v : V) :
    h2_quotFun p (Submodule.Quotient.mk v) = p v := rfl

/-- The seminorm induced by `p` on the quotient by its nullspace. -/
def h2_quotSeminorm (p : Seminorm L V) : Seminorm L (V ⧸ h2_nullSubmodule p) :=
  Seminorm.of (h2_quotFun p)
    (by
      intro x y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (h2_nullSubmodule p) x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (h2_nullSubmodule p) y
      rw [← Submodule.Quotient.mk_add, h2_quotFun_mk, h2_quotFun_mk, h2_quotFun_mk]
      exact map_add_le_add p a b)
    (by
      intro c x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (h2_nullSubmodule p) x
      rw [← Submodule.Quotient.mk_smul, h2_quotFun_mk, h2_quotFun_mk]
      exact map_smul_eq_mul p c a)

theorem h2_quotSeminorm_mk (p : Seminorm L V) (v : V) :
    h2_quotSeminorm p (Submodule.Quotient.mk v) = p v := rfl

end Kernel

theorem thm_3_1_ii_proof {L : Type*} [NormedField L] {V : Type*} [AddCommGroup V] [Module L V]
    (p : Seminorm L V) :
    ∃ Mnull : Submodule L V, (∀ v, v ∈ Mnull ↔ p v = 0) ∧
      ∃ pbar : Seminorm L (V ⧸ Mnull), (∀ v, pbar (Submodule.Quotient.mk v) = p v) ∧
        ∀ w, pbar w = 0 → w = 0 := by
  refine ⟨h2_nullSubmodule p, fun v => Iff.rfl, h2_quotSeminorm p,
    h2_quotSeminorm_mk p, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (h2_nullSubmodule p) w
  rw [h2_quotSeminorm_mk] at hw
  exact (Submodule.Quotient.mk_eq_zero (h2_nullSubmodule p)).mpr hw

/-! ## Proposition 4.1: the tube bound for one isogeny class -/

theorem prop_4_1_proof {Pt X : Type*} [AddCommGroup Pt] [AddCommGroup X] (g : ℕ) (hg : 2 ≤ g)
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
  intro P hP PH hPH Q hPQ hQ
  rcases le_or_gt (hhat P) 1 with hP1 | hP1
  · exact le_max_of_le_left hP1
  apply le_max_of_le_right
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  set ε := min (1 / 2) (1 / (8 * Δ * g * K)) with hε
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 / (8 * Δ * g * K) := min_le_right _ _
  -- `K ε ≤ 1 / (8 Δ g) ≤ 1 / (16 Δ)`
  have hKε : K * ε * (16 * Δ) ≤ 1 := by
    have h8 : 0 < 8 * Δ * g * K := by positivity
    have hKε' : K * ε ≤ 1 / (16 * Δ) :=
      calc K * ε ≤ K * (1 / (8 * Δ * g * K)) := mul_le_mul_of_nonneg_left hε2 hK.le
        _ = 1 / (8 * Δ * g) := by field_simp
        _ ≤ 1 / (16 * Δ) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
    rwa [le_div_iff₀ (by positivity)] at hKε'
  rw [max_eq_right hP1.le] at hQ
  have hP0 : 0 ≤ hhat P := by linarith
  -- the subgroup part: `ĥ(P_H) ≤ (1 + ε) ĥ(P) ≤ 3/2 ĥ(P)`
  have hPHeq : PH = P - Q := by rw [hPQ, add_sub_cancel_right]
  have hPHle : hhat PH ≤ hhat P + hhat Q := by rw [hPHeq]; exact hsub P Q
  have hεP : ε * hhat P ≤ 1 / 2 * hhat P := mul_le_mul_of_nonneg_right hε1 hP0
  obtain ⟨f, hfT, hfPH⟩ := h42 PH hPH
  have hA : hX (f PH) * (8 * Δ) ≤ hhat PH := by rwa [le_div_iff₀ (by positivity)] at hfPH
  -- the perturbation: `16 Δ ĥ_φ(f(Q)) ≤ ĥ(P)`
  have hfQ := hpert f hfT Q
  have e1 : 16 * Δ * hX (f Q) ≤ 16 * Δ * (K * hhat Q) :=
    mul_le_mul_of_nonneg_left hfQ (by positivity)
  have e2 : 16 * Δ * K * hhat Q ≤ 16 * Δ * K * (ε * hhat P) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have e3 : K * ε * (16 * Δ) * hhat P ≤ 1 * hhat P := mul_le_mul_of_nonneg_right hKε hP0
  -- the point itself: `ĥ_φ(f(P)) ≤ ĥ_φ(f(P_H)) + ĥ_φ(f(Q))`
  have hfP : f P = f PH + f Q := by rw [hPQ, map_add]
  have hXfP : hX (f P) ≤ hX (f PH) + hX (f Q) := by rw [hfP]; exact hXsub _ _
  have e4 : 2 * Δ * hX (f P) ≤ 2 * Δ * (hX (f PH) + hX (f Q)) :=
    mul_le_mul_of_nonneg_left hXfP (by positivity)
  -- the lower bounds (4.1) and Lemma 2.1(1)
  have h41P := h41 f hfT P hP
  have hB : weil P ≤ (hX (f P) + (Cmax + Cφ)) * (2 * Δ) := by
    rw [sub_sub, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h41P
    exact h41P
  have hwP := hweil P hP
  have hgoal : 16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ) =
      8 / 3 * (2 * Δ * (Cmax + Cφ) + g * Cφ) := by
    field_simp
    ring
  rw [hgoal]
  linarith

/-- Proposition 4.1 for `g = 1`. -/
theorem prop_4_1_g1_proof {Pt : Type*} [AddCommGroup Pt] (hhat : Pt → ℝ) (curve Hset : Set Pt)
    (hsub : ∀ P Q, hhat (P + Q) ≤ hhat P + hhat Q) (hzero : ∀ PH ∈ Hset, hhat PH = 0) :
    TubeBound hhat curve Hset (1 / 2) (1 / 2) := by
  intro P _ PH hPH Q hPQ hQ
  have h1 : hhat P ≤ hhat Q := by
    have hs := hsub PH Q
    rw [← hPQ, hzero PH hPH, zero_add] at hs
    exact hs
  rcases le_or_gt (hhat P) 1 with hP1 | hP1
  · rw [max_eq_left hP1] at hQ
    linarith
  · rw [max_eq_right hP1.le] at hQ
    linarith

/-! ## Section 4.2: reduction to the isogeny classes -/

theorem sec_4_2_reduction_proof {Pt : Type*} [AddCommGroup Pt] {s : ℕ} {Pt' : Fin s → Type*}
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
  intro P hP PH hPH Q hPQ hQ
  obtain ⟨hB1, hB2, hB3⟩ := hB₀
  rcases le_or_gt (hhat P) (max 1 (2 * c₂ / c₁)) with hsmall | hsmall
  · exact hsmall.trans (max_le hB1 hB2)
  have hP1 : 1 < hhat P := lt_of_le_of_lt (le_max_left _ _) hsmall
  have hP2 : 2 * c₂ / c₁ < hhat P := lt_of_le_of_lt (le_max_right _ _) hsmall
  have hc2 : 2 * c₂ < hhat P * c₁ := by rwa [div_lt_iff₀ hc₁] at hP2
  have hP0 : 0 ≤ hhat P := by linarith
  obtain ⟨ν, hPHν⟩ := hsplit PH hPH
  rw [max_eq_right hP1.le] at hQ
  have hlow := h47 ν P hP
  have hsum : proj ν P = proj ν PH + proj ν Q := by rw [hPQ, map_add]
  -- the small part stays small: `ĥ_ν(proj Q) ≤ ε_ν max(1, ĥ_ν(proj P))`
  have hQν : hν ν (proj ν Q) ≤ ε ν * max 1 (hν ν (proj ν P)) := by
    have hd := hdmax ν
    have e1 := h46 ν Q
    have e2 : dmax ν * hhat Q ≤ dmax ν * (ε₀ * hhat P) := mul_le_mul_of_nonneg_left hQ hd.le
    have e3 : dmax ν * ε₀ ≤ ε ν * min 1 c₁ / 2 := by
      have hε₀ν := hε₀ ν
      rw [le_div_iff₀ (by positivity)] at hε₀ν
      linarith
    have e4 : dmax ν * ε₀ * hhat P ≤ ε ν * min 1 c₁ / 2 * hhat P :=
      mul_le_mul_of_nonneg_right e3 hP0
    have hmin : min 1 c₁ ≤ c₁ := min_le_right _ _
    have e5 : min 1 c₁ * hhat P / 2 ≤ max 1 (hν ν (proj ν P)) := by
      have hm : min 1 c₁ * hhat P ≤ c₁ * hhat P := mul_le_mul_of_nonneg_right hmin hP0
      have hmax := le_max_right 1 (hν ν (proj ν P))
      linarith
    have e6 : ε ν * (min 1 c₁ * hhat P / 2) ≤ ε ν * max 1 (hν ν (proj ν P)) :=
      mul_le_mul_of_nonneg_left e5 (hε ν)
    linarith
  have hup := htube ν (proj ν P) (hcurve ν P hP) (proj ν PH) hPHν (proj ν Q) hsum hQν
  have hBν := hB3 ν
  rw [div_le_iff₀ hc₁] at hBν
  have hfin : c₁ * hhat P ≤ c₁ * B₀ := by linarith
  exact le_of_mul_le_mul_left hfin hc₁

/-! ## Theorem 1.1 from Theorem 1.2 -/

theorem thm_1_1_from_1_2_proof {Pt : Type*} [AddCommGroup Pt] (hhat weil : Pt → ℝ)
    (curve Hset : Set Pt) (ε₀ B₀ Csum : ℝ) (hε₀ : 0 ≤ ε₀)
    (htube : TubeBound hhat curve Hset ε₀ B₀) (hzero : hhat 0 = 0)
    (hcomp : ∀ P, |weil P - hhat P| ≤ Csum) :
    ∀ P ∈ curve ∩ Hset, hhat P ≤ B₀ ∧ weil P ≤ B₀ + Csum := by
  rintro P ⟨hPc, hPH⟩
  have hQ : hhat 0 ≤ ε₀ * max 1 (hhat P) := by
    rw [hzero]
    exact mul_nonneg hε₀ (zero_le_one.trans (le_max_left _ _))
  have h1 : hhat P ≤ B₀ := htube P hPc P hPH 0 (add_zero P).symm hQ
  refine ⟨h1, ?_⟩
  have h2 := (abs_le.mp (hcomp P)).2
  linarith

end DrinfeldBoundedHeight
