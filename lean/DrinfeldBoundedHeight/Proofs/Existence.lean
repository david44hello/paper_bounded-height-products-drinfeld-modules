-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Proofs.Engines

/-!
# Uniform tube constants

Intersect the admissible ranges for the finitely many classes before applying
the projection argument. Starting with radius one also handles an empty family.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

private lemma p_common_constants {ι : Type*} (lo hi : ι → ℝ)
    (hpos : ∀ i, 0 < lo i) (s : Finset ι) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i ∈ s, a ≤ lo i ∧ hi i ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, zero_lt_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    refine ⟨min a (lo i), max b (hi i), lt_min ha (hpos i), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h j hj).1, (h j hj).2.trans (le_max_left _ _)⟩

/-- Theorem 1.2 in existence form from the single-class bounds and comparisons. -/
theorem thm_1_2_exists_proof {Pt : Type*} [AddCommGroup Pt] {s : ℕ} {Pt' : Fin s → Type*}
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
  let lo (ν : Fin s) := ε ν * min 1 c₁ / (2 * dmax ν)
  let hi (ν : Fin s) := (B ν + c₂) / c₁
  have hpos (ν : Fin s) : 0 < lo ν :=
    div_pos (mul_pos (hε ν) (lt_min zero_lt_one hc₁)) (mul_pos zero_lt_two (hdmax ν))
  obtain ⟨a, b, ha, h⟩ := p_common_constants lo hi hpos Finset.univ
  refine ⟨a, ha, max (max 1 (2 * c₂ / c₁)) b, ?_⟩
  exact sec_4_2_reduction_proof hhat hν proj curve Hset curveν Hν ε B dmax c₁ c₂
    (fun ν => (hε ν).le) hdmax hc₁ htube hcurve hsplit h46 h47 _ _
    (fun ν => (h ν (Finset.mem_univ _)).1)
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      fun ν => (h ν (Finset.mem_univ _)).2.trans (le_max_right _ _)⟩

end DrinfeldBoundedHeight
