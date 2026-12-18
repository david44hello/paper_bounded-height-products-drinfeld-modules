-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DrinfeldBoundedHeight.Defs.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel

/-!
The coordinate filtration gives a direct proof of density. On each successive quotient
the iterate acts by a single separable additive polynomial. We lift its division points
through the deeper terms of the filtration and test vanishing one variable at a time.
-/

namespace DrinfeldBoundedHeight

namespace FlagDensity

/-- The action of t on a Carlitz tensor power, with coordinates numbered from zero. -/
private def tensorStep {K : Type*} [Field K] {d : ℕ} (q : ℕ) (t : K)
    (x : Fin d → K) (i : Fin d) : K :=
  t * x i + if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else
    x ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ^ q

/-- Membership in the linear subspace cut out by the first k coordinates. -/
private def inFlag {K : Type*} [Zero K] {d : ℕ} (k : ℕ) (x : Fin d → K) : Prop :=
  ∀ i : Fin d, i.val < k → x i = 0

open Matrix

variable {K : Type*} [Field K] {p q : ℕ}

/-- Pullback on arbitrary functions is linear even though the point map need not be. -/
private def pull (T : (Fin p → K) → (Fin p → K)) : Module.End K ((Fin p → K) → K) where
  toFun g := fun x => g (T x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pull_pow (T : (Fin p → K) → (Fin p → K)) (n : ℕ)
    (g : (Fin p → K) → K) (x : Fin p → K) :
    (pull T ^ n) g x = g (T^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply]
    exact ih (T x)

private noncomputable def shift (p q : ℕ) (t : K) : Module.End K ((Fin p → K) → K) :=
  pull (tensorStep q t) - algebraMap K _ t

private lemma shift_apply (t : K) (g : (Fin p → K) → K) (x : Fin p → K) :
    shift p q t g x = g (tensorStep q t x) - t * g x := by
  rw [shift, Algebra.algebraMap_eq_smul_one]
  rfl

private lemma shift_coord (t : K) (i : Fin p) :
    shift p q t (fun x => x i) =
      if h : i.val + 1 < p then fun x => x ⟨i.val + 1, h⟩ else
        fun x => x ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ^ q := by
  funext x
  rw [shift_apply, tensorStep, add_sub_cancel_left]
  split <;> rfl

private lemma shift_to_coord (t : K) (hp : 0 < p) (n : ℕ) (hn : n < p) :
    (shift p q t ^ n) (fun x => x ⟨0, hp⟩) = fun x => x ⟨n, hn⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), shift_coord, dite_eq_left hn]

private lemma shift_cycle (t : K) (hp : 0 < p) :
    (shift p q t ^ p) (fun x => x ⟨0, hp⟩) = fun x => x ⟨0, hp⟩ ^ q := by
  let n := p - 1
  have hn : n < p := by omega
  have hn' : n + 1 = p := by omega
  rw [show shift p q t ^ p = shift p q t * shift p q t ^ n from
    (congrArg (shift p q t ^ ·) hn'.symm).trans (pow_succ' _ _)]
  rw [Module.End.mul_apply, shift_to_coord t hp n hn, shift_coord, dite_eq_right]
  exact Nat.not_lt.mpr hn'.ge

private lemma shift_frob (t : K) (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) (hn : n < p) (x : Fin p → K) (hx : inFlag n x) :
    (shift p q t ^ n) (fun y => y ⟨0, hp⟩ ^ q) x = x ⟨n, hn⟩ ^ q := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hn' : n < p := by omega
    have hy : inFlag n (tensorStep q t x) := by
      intro j hj
      have hj' : j.val + 1 < p := by omega
      rw [tensorStep, dite_eq_left hj', hx j (by omega), hx _ (Nat.succ_lt_succ hj),
        mul_zero, zero_add]
    rw [pow_succ', Module.End.mul_apply, shift_apply, ih hn' _ hy,
      ih hn' _ (fun i hi => hx i (by omega)), hx ⟨n, hn'⟩ (Nat.lt_succ_self n),
      zero_pow hq.ne', mul_zero, sub_zero]
    rw [tensorStep, dite_eq_left hn, hx ⟨n, hn'⟩ (Nat.lt_succ_self n), mul_zero, zero_add]

section
variable [Fact p.Prime] [CharP K p]

/-- On the successive one-dimensional quotients, the p-th iterate has the
same scalar action. This avoids expanding the full skew-polynomial matrix. -/
private lemma on_quotient (t : K) (hq : 0 < q) (x : Fin p → K)
    (i : Fin p) (hx : inFlag i.val x) :
    (tensorStep q t)^[p] x i = t ^ p * x i + x i ^ q := by
  let T := @tensorStep K _ p q t
  let R := Module.End K ((Fin p → K) → K)
  let _ : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  have hp : 0 < p := Nat.zero_lt_of_lt i.isLt
  have hc : Commute (pull T) (algebraMap K R t) := (Algebra.commutes t (pull T)).symm
  have hpow : shift p q t ^ p = pull T ^ p - algebraMap K R (t ^ p) := by
    rw [shift, sub_pow_char_of_commute p hc, map_pow]
  have hcyc : (shift p q t ^ p) (fun y => y i) x = x i ^ q := by
    have hi := shift_to_coord (q := q) t hp i.val i.isLt
    change (shift p q t ^ i.val) (fun y => y ⟨0, hp⟩) = fun y => y i at hi
    rw [← hi, ← Module.End.mul_apply, ← pow_add, Nat.add_comm, pow_add,
      Module.End.mul_apply, shift_cycle t hp, shift_frob t hp hq i.val i.isLt x hx]
  rw [hpow, LinearMap.sub_apply, Pi.sub_apply, pull_pow, Algebra.algebraMap_eq_smul_one] at hcyc
  exact (sub_eq_iff_eq_add'.mp hcyc)

end

section Scalar

open Polynomial

private def killed {M : Type*} [Zero M] (S : M → M) (x : M) : Prop :=
  ∃ n : ℕ, S^[n] x = 0

/-- A surjection with a nontrivial kernel gives an infinite backward orbit of zero.
Otherwise the restriction to the backward orbit would be a finite permutation. -/
private lemma infinite_killed (s : K → K) (h0 : s 0 = 0)
    (hs : Function.Surjective s) (hker : ∃ z ≠ 0, s z = 0) :
    Set.Infinite {z | killed s z} := by
  intro hfin
  let _ : Finite {z // killed s z} := hfin.to_subtype
  let g : {z // killed s z} → {z // killed s z} := fun z => ⟨s z, by
    obtain ⟨n, hn⟩ := z.property
    refine ⟨n, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hn, h0]⟩
  have hsur : Function.Surjective g := by
    rintro ⟨y, n, hn⟩
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨⟨z, n + 1, hn⟩, rfl⟩
  obtain ⟨z, hz, hsz⟩ := hker
  have he : g ⟨z, 1, hsz⟩ = g ⟨0, 0, rfl⟩ := Subtype.ext (hsz.trans h0.symm)
  exact hz (congrArg Subtype.val (Finite.injective_iff_surjective.mpr hsur he))

variable [IsAlgClosed K]

private lemma scalar_onto (a : K) (hq : 1 < q) :
    Function.Surjective (fun z : K => a * z + z ^ q) := by
  intro b
  have hd : (X ^ q + C a * X - C b).degree ≠ 0 := by
    have h₁ : (C a * X).degree < (X ^ q : K[X]).degree := by
      rw [degree_X_pow]
      exact lt_of_le_of_lt (degree_C_mul_X_le a) (by exact_mod_cast hq)
    have h₂ : (C b).degree < (X ^ q + C a * X).degree := by
      rw [degree_add_eq_left_of_degree_lt h₁, degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_of_lt hq)
    rw [degree_sub_eq_left_of_degree_lt h₂, degree_add_eq_left_of_degree_lt h₁,
      degree_X_pow]
    exact_mod_cast (Nat.zero_lt_of_lt hq).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨x, ?_⟩
  simpa [IsRoot, sub_eq_zero, add_comm] using hx

private lemma scalar_infinite (a : K) (ha : a ≠ 0) (hq : 1 < q) :
    Set.Infinite {z | killed (fun z : K => a * z + z ^ q) z} := by
  apply infinite_killed _ (by simp [zero_pow (Nat.zero_lt_of_lt hq).ne']) (scalar_onto a hq)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (show 0 < q - 1 by omega)
  refine ⟨z, ?_, ?_⟩
  · intro he
    rw [he, zero_pow (by omega)] at hz
    exact ha (neg_eq_zero.mp hz.symm)
  · rw [← Nat.sub_add_cancel (Nat.zero_lt_of_lt hq), pow_succ, hz, neg_mul, add_neg_cancel]

end Scalar

section Flag

variable {i k : ℕ} {x y : Fin p → K}

private lemma flag_add (hx : inFlag k x) (hy : inFlag k y) : inFlag k (x + y) := by
  intro j hj
  rw [Pi.add_apply, hx j hj, hy j hj, zero_add]

private lemma flag_sub_succ (hi : i < p) (hx : inFlag i x) (hy : inFlag i y)
    (he : x ⟨i, hi⟩ = y ⟨i, hi⟩) : inFlag (i + 1) (x - y) := by
  intro j hj
  rw [Pi.sub_apply, sub_eq_zero]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
  · rw [hx j h, hy j h]
  · rwa [show j = ⟨i, hi⟩ from Fin.ext h]

private def axis (j : Fin p) (a : K) : Fin p → K := fun l => if l = j then a else 0

private lemma flag_axis (hi : i < p) (a : K) : inFlag i (axis ⟨i, hi⟩ a) := by
  intro l hl
  exact ite_eq_right (show l ≠ ⟨i, hi⟩ from fun h => (Nat.ne_of_lt hl) (congrArg Fin.val h))

private lemma flag_last (hx : inFlag p x) : x = 0 := funext fun j => hx j j.isLt

variable (S : (Fin p → K) →+ (Fin p → K)) (s : K → K)
    (hdiag : ∀ (y : Fin p → K) (j : Fin p), inFlag j.val y → S y j = s (y j))
    (h0 : s 0 = 0) (hs : Function.Surjective s)

include hdiag h0 in
private lemma stable (hx : inFlag k x) : inFlag k (S x) := by
  intro j hj
  rw [hdiag x j (fun l hl => hx l (hl.trans hj)), hx j hj, h0]

/- Solve one scalar equation, then correct the error in the next subspace. -/
include hdiag h0 in
private lemma lift_step (hi : i < p)
    (hnext : ∀ z, inFlag (i + 1) z → ∃ w, inFlag (i + 1) w ∧ S w = z)
    (hy : inFlag i y) (a : K) (ha : s a = y ⟨i, hi⟩) :
    ∃ x, inFlag i x ∧ x ⟨i, hi⟩ = a ∧ S x = y := by
  let j : Fin p := ⟨i, hi⟩
  let u := axis j a
  have hu : inFlag i u := flag_axis hi a
  have huj : u j = a := ite_eq_left rfl
  have he : y j = S u j := by rw [hdiag u j hu, huj, ha]
  obtain ⟨w, hw, hw'⟩ := hnext _ (flag_sub_succ hi hy (stable S s hdiag h0 hu) he)
  refine ⟨u + w, flag_add hu (fun l hl => hw l (by omega)), ?_, ?_⟩
  · rw [Pi.add_apply, hw _ (Nat.lt_succ_self _), add_zero]
    exact huj
  · rw [map_add, hw', add_sub_cancel]

include hdiag h0 hs in
private lemma onto_flag (hk : k ≤ p) :
    ∀ y, inFlag k y → ∃ x, inFlag k x ∧ S x = y := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro y hy
    rw [flag_last hy]
    exact ⟨0, fun _ _ => rfl, map_zero _⟩
  | of_succ i hi ih =>
    intro y hy
    obtain ⟨a, ha⟩ := hs (y ⟨i, hi⟩)
    obtain ⟨x, hx, _, he⟩ := lift_step S s hdiag h0 hi ih hy a ha
    exact ⟨x, hx, he⟩

include hdiag h0 hs in
private lemma lift_killed (hi : i < p) {a : K} (ha : killed s a) :
    ∃ x, inFlag i x ∧ x ⟨i, hi⟩ = a ∧ killed S x := by
  obtain ⟨n, hn⟩ := ha
  induction n generalizing a with
  | zero =>
    change a = 0 at hn
    exact ⟨0, fun _ _ => rfl, hn.symm, 0, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨y, hy, he, m, hm⟩ := ih hn
    obtain ⟨x, hx, hj, hxy⟩ := lift_step S s hdiag h0 hi
      (onto_flag S s hdiag h0 hs hi) hy a he.symm
    exact ⟨x, hx, hj, m + 1, by rw [Function.iterate_succ_apply, hxy, hm]⟩

end Flag

section Density

open Polynomial

private lemma polynomial_line (P : MvPolynomial (Fin p) K) (x y : Fin p → K) (j : Fin p) :
    ∃ r : K[X], ∀ z, r.eval z = MvPolynomial.eval (x + (axis j z + y)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a, fun z => by simp⟩
  | add P Q ih₁ ih₂ =>
    obtain ⟨r, hr⟩ := ih₁
    obtain ⟨s, hs⟩ := ih₂
    exact ⟨r + s, fun z => by rw [eval_add, hr, hs, map_add]⟩
  | mul_X P l ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * (C (x l) + ((if l = j then X else 0) + C (y l))), fun z => ?_⟩
    by_cases h : l = j <;> simp [hr, axis, h]

variable (S : (Fin p → K) →+ (Fin p → K))

private lemma killed_add (x y : Fin p → K) (hx : killed S x) (hy : killed S y) :
    killed S (x + y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hadd (d : ℕ) : S^[d] (x + y) = S^[d] x + S^[d] y := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hz : S 0 = 0 := map_zero _
  refine ⟨m + n, ?_⟩
  rw [hadd, Function.iterate_add_apply _ _ _ y, hn, Function.iterate_fixed hz,
    Nat.add_comm, Function.iterate_add_apply, hm, Function.iterate_fixed hz, add_zero]

/-- Start with torsion points. At each step, vanishing on translates by the deeper
subspace gives infinitely many scalar zeros on the new coordinate line. -/
private lemma dense_flag (s : K → K)
    (hdiag : ∀ (y : Fin p → K) (j : Fin p), inFlag j.val y → S y j = s (y j))
    (h0 : s 0 = 0) (hs : Function.Surjective s) (hi : Set.Infinite {z | killed s z})
    {k : ℕ} (hk : k ≤ p) (P : MvPolynomial (Fin p) K)
    (hP : ∀ x, inFlag k x → killed S x → MvPolynomial.eval x P = 0) :
    ∀ y, inFlag k y → MvPolynomial.eval y P = 0 := by
  have extend {i : ℕ} (hip : i ≤ p) (hki : k ≤ i) :
      ∀ x, inFlag k x → killed S x → ∀ y, inFlag i y →
        MvPolynomial.eval (x + y) P = 0 := by
    induction hip using Nat.decreasingInduction with
    | self =>
      intro x hx htx y hy
      rw [flag_last hy, add_zero]
      exact hP x hx htx
    | of_succ i hip ih =>
      intro x hx htx y hy
      let j : Fin p := ⟨i, hip⟩
      let v := y - axis j (y j)
      have hv : inFlag (i + 1) v :=
        flag_sub_succ hip hy (flag_axis hip (y j)) (ite_eq_left rfl).symm
      obtain ⟨r, hr⟩ := polynomial_line P x v j
      have hzero : r = 0 := by
        apply r.eq_zero_of_infinite_isRoot
        apply hi.mono
        intro z hz
        obtain ⟨w, hw, hwj, htw⟩ := lift_killed S s hdiag h0 hs hip hz
        have he : inFlag (i + 1) (axis j z - w) :=
          flag_sub_succ hip (flag_axis hip z) hw ((ite_eq_left rfl).trans hwj.symm)
        change r.eval z = 0
        rw [hr, show x + (axis j z + v) = x + w + ((axis j z - w) + v) by abel]
        exact ih (by omega) (x + w)
          (flag_add hx (fun l hl => hw l (by omega))) (killed_add S x w htx htw) _
          (flag_add he hv)
      have h := hr (y j)
      rw [hzero, eval_zero, show axis j (y j) + v = y by exact add_sub_cancel _ _] at h
      exact h.symm
  intro y hy
  simpa using extend hk le_rfl 0 (fun _ _ => rfl) ⟨0, rfl⟩ y hy

end Density

private def tensorIterate (p f : ℕ) [Fact p.Prime] [CharP K p] (t : K) :
    (Fin p → K) →+ (Fin p → K) where
  toFun := (tensorStep (p ^ f) t)^[p]
  map_zero' := by
    apply Function.iterate_fixed
    funext i
    have hq : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos _
    simp [tensorStep, zero_pow hq.ne']
  map_add' x y := by
    have aux (n : ℕ) :
        (tensorStep (p ^ f) t)^[n] (x + y) =
        (tensorStep (p ^ f) t)^[n] x + (tensorStep (p ^ f) t)^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Function.iterate_succ_apply', ih]
        funext j
        simp only [Pi.add_apply, tensorStep, mul_add]
        split
        · abel
        · rw [add_pow_char_pow]
          abel
    exact aux p

private lemma matrix_step (t : K) (p f : ℕ) [Fact p.Prime] [CharP K p] :
    carlitzT (iterateFrobenius K p f) t p = tensorStep (p ^ f) t := by
  funext x i
  rw [carlitzT, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mulVec_apply_eq_sum, mulVec_apply_eq_sum, tensorStep]
  split
  next h =>
    have he (j : Fin p) : (j.val = i.val + 1) ↔ j = ⟨i.val + 1, h⟩ :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [nilJordan, cornerUnit, h.ne, he]
  next h =>
    have he : i.val + 1 = p := by omega
    have hn (j : Fin p) : j.val ≠ p := j.isLt.ne
    have hz (j : Fin p) : j.val = 0 ↔ j = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [nilJordan, cornerUnit, hn, he, hz, iterateFrobenius_def]

end FlagDensity

open FlagDensity

@[expose] public section

/-- Theorem 1.6(2). The restriction to the flag has dense torsion by the
polynomial argument on its successive one-dimensional quotients. -/
theorem thm_1_6_ii_dense_torsion_proof {K : Type*} [Field K] [IsAlgClosed K] (p f : ℕ)
    [Fact p.Prime] [CharP K p] (hf : 1 ≤ f) (t : K) (ht : t ≠ 0) (k : ℕ) (hk1 : 1 ≤ k)
    (hkp : k < p) :
    ZariskiDenseIn
      {x | x ∈ coordSubspace (R := K) p k ∧
        ∃ n : ℕ, (carlitzT (iterateFrobenius K p f) t p)^[n] x = 0}
      (coordSubspace (R := K) p k) := by
  clear hk1
  let S := tensorIterate p f t
  let s := fun z : K => t ^ p * z + z ^ (p ^ f)
  have hq : 1 < p ^ f := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hf)
  have h0 : s 0 = 0 := by simp [s, zero_pow (Nat.zero_lt_of_lt hq).ne']
  have hd : ∀ (y : Fin p → K) (j : Fin p), inFlag j.val y → S y j = s (y j) :=
    fun y j hy => on_quotient t (Nat.zero_lt_of_lt hq) y j hy
  intro P hP
  apply dense_flag S s hd h0 (scalar_onto _ hq)
    (scalar_infinite _ (pow_ne_zero p ht) hq) hkp.le P
  rintro x hx ⟨n, hn⟩
  exact hP x ⟨hx, p * n, by rw [matrix_step, Function.iterate_mul]; exact hn⟩

end

end DrinfeldBoundedHeight
