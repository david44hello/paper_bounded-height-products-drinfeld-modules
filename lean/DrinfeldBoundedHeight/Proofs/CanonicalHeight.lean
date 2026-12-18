-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# The canonical height as a limit

Let `f : X → X` and `h : X → ℝ` satisfy `|h (f y) - D * h y| ≤ c` for all `y`, with `D > 1`.
This file proves:

* the limit `ĥ x = lim h (f^[n] x) / D ^ n` exists, with the explicit tail bound
  `c / ((D - 1) * D ^ n)`, the bound `|ĥ x - h x| ≤ c / (D - 1)`, and `ĥ (f x) = D * ĥ x`;
* the limit does not depend on the choice of map among commuting maps;
* for an additive `f` and a subadditive, even `h`, the limit is subadditive and even;
* under a finiteness property for bounded orbit points, `ĥ x = 0` exactly when the orbit of `x`
  is preperiodic;
* the limits are compatible with a map that intertwines two dynamical systems.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology Matrix

/-- One step of the normalized heights along an orbit is geometrically small. -/
theorem h1_step {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (x : X) (n : ℕ) :
    dist (h (f^[n] x) / D ^ n) (h (f^[n + 1] x) / D ^ (n + 1)) ≤ c / D * (1 / D) ^ n := by
  have hDpos : 0 < D := by linarith
  have hDn : 0 < D ^ (n + 1) := pow_pos hDpos _
  rw [Real.dist_eq, Function.iterate_succ_apply']
  have key : h (f^[n] x) / D ^ n - h (f (f^[n] x)) / D ^ (n + 1)
      = -(h (f (f^[n] x)) - D * h (f^[n] x)) / D ^ (n + 1) := by
    rw [pow_succ]
    field_simp
    ring
  have hrhs : c / D * (1 / D) ^ n = c / D ^ (n + 1) := by
    rw [one_div_pow, pow_succ]
    field_simp
  rw [key, abs_div, abs_neg, abs_of_pos hDn, hrhs]
  exact div_le_div_of_nonneg_right (hc _) hDn.le

/-- The ratio `1 / D` is below one. -/
theorem h1_ratio_lt_one (D : ℝ) (hD : 1 < D) : 1 / D < 1 := by
  rw [div_lt_one (by linarith)]
  exact hD

/-- The normalized heights along an orbit converge. -/
theorem h1_exists_limit {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (x : X) :
    ∃ L, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / D) (c / D) (h1_ratio_lt_one D hD) (h1_step f h D c hD hc x))

/-- The explicit tail bound for the convergence of the normalized heights. -/
theorem h1_tail {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (x : X) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 L)) (n : ℕ) :
    |h (f^[n] x) / D ^ n - L| ≤ c / ((D - 1) * D ^ n) := by
  have hb := dist_le_of_le_geometric_of_tendsto (1 / D) (c / D) (h1_ratio_lt_one D hD)
    (h1_step f h D c hD hc x) hL n
  rw [Real.dist_eq] at hb
  have hD0 : D ≠ 0 := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  have hrhs : c / D * (1 / D) ^ n / (1 - 1 / D) = c / ((D - 1) * D ^ n) := by
    rw [one_div_pow]
    field_simp
  rwa [hrhs] at hb

/-- The limit along the orbit of `f x` is `D` times the limit along the orbit of `x`. -/
theorem h1_map_eq {X : Type*} (f : X → X) (h : X → ℝ) (D : ℝ) (hD : 1 < D) (x : X)
    {L L' : ℝ} (hL : Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 L))
    (hL' : Tendsto (fun n : ℕ => h (f^[n] (f x)) / D ^ n) atTop (𝓝 L')) :
    L' = D * L := by
  have hshift : Tendsto (fun n : ℕ => D * (h (f^[n + 1] x) / D ^ (n + 1))) atTop (𝓝 (D * L)) :=
    (hL.comp (tendsto_add_atTop_nat 1)).const_mul D
  have hfun : (fun n : ℕ => D * (h (f^[n + 1] x) / D ^ (n + 1)))
      = fun n : ℕ => h (f^[n] (f x)) / D ^ n := by
    funext n
    have hD0 : D ≠ 0 := by linarith
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  rw [hfun] at hshift
  exact tendsto_nhds_unique hL' hshift

/-- A function multiplied by `D` under `f` is multiplied by `D ^ n` under `f^[n]`. -/
theorem h1_iterate_mul {X : Type*} (f : X → X) (g : X → ℝ) (D : ℝ)
    (hmap : ∀ y, g (f y) = D * g y) (y : X) (n : ℕ) : g (f^[n] y) = D ^ n * g y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hmap, ih, pow_succ]
    ring

/-- `c / D ^ n` tends to zero when `D > 1`. -/
theorem h1_const_div_pow_tendsto (D c : ℝ) (hD : 1 < D) :
    Tendsto (fun n : ℕ => c / D ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hD)

/-- Two sequences whose distance is at most `c / D ^ n`, `D > 1`, have the same limit. -/
theorem h1_tendsto_of_close {a b : ℕ → ℝ} {L c D : ℝ} (hD : 1 < D)
    (hab : ∀ n, |a n - b n| ≤ c / D ^ n) (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  have he := h1_const_div_pow_tendsto D c hD
  have hlo : Tendsto (fun n => b n - c / D ^ n) atTop (𝓝 L) := by simpa using hb.sub he
  have hhi : Tendsto (fun n => b n + c / D ^ n) atTop (𝓝 L) := by simpa using hb.add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · have := (abs_sub_le_iff.1 (hab n)).2
    simp only
    linarith
  · have := (abs_sub_le_iff.1 (hab n)).1
    simp only
    linarith

theorem lemma_2_1_i_proof {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) :
    ∃ hhat : X → ℝ,
      (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) ∧
      (∀ x (n : ℕ), |h (f^[n] x) / D ^ n - hhat x| ≤ c / ((D - 1) * D ^ n)) ∧
      (∀ x, |hhat x - h x| ≤ c / (D - 1)) ∧
      (∀ x, hhat (f x) = D * hhat x) := by
  choose hhat hlim using h1_exists_limit f h D c hD hc
  refine ⟨hhat, hlim, fun x n => h1_tail f h D c hD hc x (hlim x) n, fun x => ?_,
    fun x => h1_map_eq f h D hD x (hlim x) (hlim (f x))⟩
  have h0 := h1_tail f h D c hD hc x (hlim x) 0
  rw [abs_sub_comm]
  simpa using h0

theorem lemma_2_1_iv_proof {X Y : Type*} (fX : X → X) (fY : Y → Y) (φ : X → Y) (hX : X → ℝ)
    (hY : Y → ℝ) (D d c : ℝ) (hD : 1 < D) (hcomm : ∀ x, φ (fX x) = fY (φ x))
    (hφ : ∀ y, |hY (φ y) - d * hX y| ≤ c) (hatX : X → ℝ) (hatY : Y → ℝ)
    (limX : ∀ x, Tendsto (fun n : ℕ => hX (fX^[n] x) / D ^ n) atTop (𝓝 (hatX x)))
    (limY : ∀ y, Tendsto (fun n : ℕ => hY (fY^[n] y) / D ^ n) atTop (𝓝 (hatY y))) :
    ∀ x, hatY (φ x) = d * hatX x := by
  intro x
  have hsemi : ∀ n : ℕ, fY^[n] (φ x) = φ (fX^[n] x) := fun n =>
    ((Function.Semiconj.iterate_right hcomm n) x).symm
  have hb : Tendsto (fun n : ℕ => d * (hX (fX^[n] x) / D ^ n)) atTop (𝓝 (d * hatX x)) :=
    (limX x).const_mul d
  have ha : Tendsto (fun n : ℕ => hY (fY^[n] (φ x)) / D ^ n) atTop (𝓝 (d * hatX x)) := by
    refine h1_tendsto_of_close (c := c) hD (fun n => ?_) hb
    have hDn : 0 < D ^ n := pow_pos (by linarith) n
    rw [hsemi n, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hDn]
    exact div_le_div_of_nonneg_right (hφ _) hDn.le
  exact tendsto_nhds_unique (limY (φ x)) ha

theorem lemma_2_1_i_indep_proof {X : Type*} (f₁ f₂ : X → X) (h : X → ℝ) (D₁ D₂ c₁ c₂ : ℝ)
    (hD₁ : 1 < D₁) (hD₂ : 1 < D₂)
    (hc₁ : ∀ y, |h (f₁ y) - D₁ * h y| ≤ c₁) (hc₂ : ∀ y, |h (f₂ y) - D₂ * h y| ≤ c₂)
    (hcomm : ∀ y, f₁ (f₂ y) = f₂ (f₁ y)) (x : X) (L₁ L₂ : ℝ)
    (hL₁ : Tendsto (fun n : ℕ => h (f₁^[n] x) / D₁ ^ n) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun n : ℕ => h (f₂^[n] x) / D₂ ^ n) atTop (𝓝 L₂)) :
    L₁ = L₂ := by
  obtain ⟨hhat, hlim, -, hclose, -⟩ := lemma_2_1_i_proof f₁ h D₁ c₁ hD₁ hc₁
  have hmap : ∀ y, hhat (f₂ y) = D₂ * hhat y :=
    lemma_2_1_iv_proof f₁ f₁ f₂ h h D₁ D₂ c₂ hD₁ (fun y => (hcomm y).symm) hc₂ hhat hhat
      hlim hlim
  have hlim₂ : Tendsto (fun n : ℕ => h (f₂^[n] x) / D₂ ^ n) atTop (𝓝 (hhat x)) := by
    refine h1_tendsto_of_close (c := c₁ / (D₁ - 1)) hD₂ (fun n => ?_) tendsto_const_nhds
    have hDn : 0 < D₂ ^ n := pow_pos (by linarith) n
    have hrw : h (f₂^[n] x) / D₂ ^ n - hhat x
        = (h (f₂^[n] x) - hhat (f₂^[n] x)) / D₂ ^ n := by
      rw [h1_iterate_mul f₂ hhat D₂ hmap x n]
      field_simp
    rw [hrw, abs_div, abs_of_pos hDn, abs_sub_comm]
    exact div_le_div_of_nonneg_right (hclose _) hDn.le
  rw [tendsto_nhds_unique hL₁ (hlim x), tendsto_nhds_unique hL₂ hlim₂]

theorem lemma_2_1_ii_proof {X : Type*} [AddCommGroup X] (f : X →+ X) (h : X → ℝ) (D : ℝ)
    (hD : 1 < D) (hsub : ∀ y z, h (y + z) ≤ h y + h z) (hneg : ∀ y, h (-y) = h y)
    (hhat : X → ℝ) (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) :
    (∀ x y, hhat (x + y) ≤ hhat x + hhat y) ∧ (∀ x y, hhat (x - y) ≤ hhat x + hhat y) ∧
      (∀ x, hhat (-x) = hhat x) ∧ (∀ x ζ, hhat ζ = 0 → hhat (x + ζ) = hhat x) := by
  have hDpos : 0 < D := by linarith
  have hadd : ∀ x y, hhat (x + y) ≤ hhat x + hhat y := by
    intro x y
    refine le_of_tendsto_of_tendsto' (hlim (x + y)) ((hlim x).add (hlim y)) (fun n => ?_)
    rw [iterate_map_add, ← add_div]
    exact div_le_div_of_nonneg_right (hsub _ _) (pow_pos hDpos n).le
  have hnegh : ∀ x, hhat (-x) = hhat x := by
    intro x
    refine tendsto_nhds_unique (hlim (-x)) ?_
    simpa only [iterate_map_neg, hneg] using hlim x
  have hsub' : ∀ x y, hhat (x - y) ≤ hhat x + hhat y := by
    intro x y
    have hxy := hadd x (-y)
    rwa [hnegh, ← sub_eq_add_neg] at hxy
  refine ⟨hadd, hsub', hnegh, fun x ζ hζ => le_antisymm ?_ ?_⟩
  · simpa [hζ] using hadd x ζ
  · have hxz := hsub' (x + ζ) ζ
    rwa [add_sub_cancel_right, hζ, add_zero] at hxz

theorem lemma_2_1_iii_proof {X : Type*} (f : X → X) (h : X → ℝ) (D c : ℝ) (hD : 1 < D)
    (hc : ∀ y, |h (f y) - D * h y| ≤ c) (hhat : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / D ^ n) atTop (𝓝 (hhat x))) (x : X)
    (hN : ∀ B : ℝ, {y | y ∈ Set.range (fun n : ℕ => f^[n] x) ∧ h y ≤ B}.Finite) :
    hhat x = 0 ↔ ∃ n₁ n₂ : ℕ, n₂ < n₁ ∧ f^[n₁] x = f^[n₂] x := by
  obtain ⟨hhat', hlim', -, hclose, hmap⟩ := lemma_2_1_i_proof f h D c hD hc
  have hsame : hhat' = hhat := funext fun y => tendsto_nhds_unique (hlim' y) (hlim y)
  subst hsame
  constructor
  · intro h0
    have hbound : ∀ n : ℕ, h (f^[n] x) ≤ c / (D - 1) := by
      intro n
      have hn := hclose (f^[n] x)
      rw [h1_iterate_mul f hhat' D hmap x n, h0, mul_zero, zero_sub, abs_neg] at hn
      exact (le_abs_self _).trans hn
    have hfin : (Set.range (fun n : ℕ => f^[n] x)).Finite := by
      refine (hN (c / (D - 1))).subset ?_
      rintro y ⟨n, rfl⟩
      exact ⟨⟨n, rfl⟩, hbound n⟩
    have hninj : ¬ Function.Injective (fun n : ℕ => f^[n] x) := fun hinj =>
      Set.infinite_range_of_injective hinj hfin
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hninj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨b, a, hlt, hab.symm⟩
    · exact ⟨a, b, hlt, hab⟩
  · rintro ⟨n₁, n₂, hlt, hfix⟩
    have e1 := h1_iterate_mul f hhat' D hmap x n₁
    have e2 := h1_iterate_mul f hhat' D hmap x n₂
    rw [hfix, e2] at e1
    have hne : D ^ n₂ - D ^ n₁ ≠ 0 := sub_ne_zero.2 (pow_lt_pow_right₀ hD hlt).ne
    have hprod : (D ^ n₂ - D ^ n₁) * hhat' x = 0 := by rw [sub_mul, e1, sub_self]
    exact (mul_eq_zero.1 hprod).resolve_left hne

end DrinfeldBoundedHeight
