-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choosing the coefficient box

First choose the size so that the approximation term is small enough. Only
then take a common upper bound for the finitely many additive errors on the
curve. These constants need not be bounded as the size varies.
-/

@[expose] public section

namespace DrinfeldBoundedHeight

open Filter Topology

private lemma p_choose_threshold {g r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (A Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ Y : ℝ, ∀ X ≥ Y, (A * X ^ (-1 / ((g : ℝ) - 1))) ^ r ≤ 1 / (8 * Δ) := by
  have hpos : 0 < (g : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hg)
  have ht : Tendsto (fun X : ℝ => (A * X ^ (-1 / ((g : ℝ) - 1))) ^ r) atTop (𝓝 0) := by
    have ht' := ((tendsto_const_nhds (x := A)).mul
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hpos))).pow r
    simpa only [neg_div, mul_zero, zero_pow (Nat.ne_of_gt hr)] using ht'
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (show 0 < 1 / (8 * Δ) by positivity))
  exact ⟨Y, fun X hX => (hY X hX).le⟩

/-- Apply the explicit tube estimate with the selected box and uniform error. -/
theorem p_box_selection {L : Type*} [NontriviallyNormedField L] (ϖ : L)
    {R : Type*} [CommRing R] (ι : R →+* L) (e : ℕ)
    (Bord : ℝ) (hBord : 0 < Bord)
    (hboxes : ∀ Y : ℝ, ∃ X : ℝ, Y ≤ X ∧ 1 < X ∧ ∃ B : Finset R,
      (0 : R) ∈ B ∧ (∀ a ∈ B, ∀ b ∈ B, a - b ∈ B) ∧
      (B.card : ℝ) = X ^ e ∧ ∀ a ∈ B, ‖ι a‖ < Bord * X)
    {Xpt : Type*} [AddCommGroup Xpt] [Module R Xpt] (h : Xpt → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (g : ℕ) (hg : 2 ≤ g) (weil : (Fin g → Xpt) → ℝ) (curve Hset : Set (Fin g → Xpt))
    (Δ Cφ : ℝ) (hΔ : 0 < Δ)
    (hlower : ∀ α : Fin g → R, α ≠ 0 → ∃ C : ℝ, ∀ P ∈ curve,
      weil P / (2 * Δ) - C - Cφ ≤ h (∑ i, α i • P i))
    (hfull : ∀ X : ℝ, 1 < X → ∀ B : Finset R, (0 : R) ∈ B →
      (∀ a ∈ B, ∀ b ∈ B, a - b ∈ B) → (B.card : ℝ) = X ^ e →
      (∀ a ∈ B, ‖ι a‖ < Bord * X) → ∀ Cmax : ℝ,
      (∀ α : Fin g → R, (∀ i, α i ∈ B) → α ≠ 0 → ∀ P ∈ curve,
        weil P / (2 * Δ) - Cmax - Cφ ≤ h (∑ i, α i • P i)) →
      (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord * X ^ (-1 / ((g : ℝ) - 1))) ^ r ≤ 1 / (8 * Δ) →
      TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset
        (min (1 / 2) (1 / (8 * Δ * g * (Bord * X) ^ r)))
        (max 1 (16 * Δ / 3 * (Cmax + (1 + g / (2 * Δ)) * Cφ)))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, TubeBound (fun P : Fin g → Xpt => ∑ i, h (P i)) curve Hset ε₀ B₀ := by
  classical
  obtain ⟨Y, hY⟩ := p_choose_threshold hg hr (((g : ℝ) - 1) * ‖ϖ‖⁻¹ ^ 3 * Bord) Δ hΔ
  obtain ⟨X, hYX, hX, B, hB0, hBsub, hcard, hsize⟩ := hboxes Y
  let I := {a : Fin g → B // (fun i => (a i : R)) ≠ 0}
  choose C hC using fun a : I => hlower (fun i => (a.val i : R)) a.property
  obtain ⟨Cmax, hmax⟩ := (Set.finite_range C).bddAbove
  have h41 (α : Fin g → R) (hα : ∀ i, α i ∈ B) (hne : α ≠ 0) (P) (hP : P ∈ curve) :
      weil P / (2 * Δ) - Cmax - Cφ ≤ h (∑ i, α i • P i) := by
    let a : I := ⟨fun i => ⟨α i, hα i⟩, hne⟩
    have ha : C a ≤ Cmax := hmax (Set.mem_range_self a)
    exact (sub_le_sub (sub_le_sub_left ha _) le_rfl).trans (hC a P hP)
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX0 := zero_lt_one.trans hX
  refine ⟨_, ?_, _, hfull X hX B hB0 hBsub hcard hsize Cmax h41 (hY X hYX)⟩
  exact lt_min (by positivity) (by positivity)

end DrinfeldBoundedHeight
