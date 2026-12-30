module

public import FractionalCliqueThreshold.FarkasDuality
public import Mathlib.Tactic

/-!
# Kernel-Verified Exact $r = 4$ Rule-B Blow-Up Dual Certificates for $q = 5, \dots, 9$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module certifies in the Lean 4.37.0 kernel (using pure `decide` / `decide +kernel` and
algebraic tactics with zero `sorry`, zero custom axioms, and zero `native_decide`):
1. Exact 15-type Rule-B profile count algebra (`profileCountsR4`), Vandermonde partition identity
   (`profileCountsR4_sum_eq_choose4`), exact ordered quartic polynomial identity
   (`fifteenClass_ordered_total_eq`), universal all-`s ≥ 3` strict negativity criterion
   (`ordered_target_r4_neg_for_all_s_ge_three`), and Rule-B minimum triple-codegree bound
   (`blowup_min_codegree_r4`).
2. Sound decidable 15-type Rule-B profile checker (`allProfilesR4Nonneg`,
   `profileDotR4_nonneg_of_allProfilesR4Nonneg`).
3. Exact base 4-graph edge counts, vertex bounds, and exact maximum triple codegree `D = 1`
   (`∀ x y z, tripleCodeg quads x y z ≤ 1` and `∃ x y z, tripleCodeg quads x y z = 1`) for all
   four base 4-uniform hypergraphs:
   - `AG(3,2) = SQS(8)` (`m0 = 8`, `14` quads, `D = 1`),
   - `MaxPack(12)` (`m0 = 12`, `51` quads, `D = 1`),
   - `PSL(2,19) SQS(20)` (`m0 = 20`, `285` quads, `D = 1`),
   - `AG(5,2) = SQS(32)` (`m0 = 32`, `1240` quads, `D = 1`).
4. For all five $r = 4$ Rule-B blow-up dual lower-bound witnesses ($q = 5, 6, 7, 8, 9$,
   lower bounds `9/10, 13/14, 23/24, 37/38, 45/46`):
   - Exact nonnegativity `0 ≤ profileDotR4 q k_in mode y15` across every valid Rule-B profile,
   - Exact match of `(r4PolyA, r4PolyB, r4PolyC)`,
   - Strict negativity `s^2 * (A_ord * s^2 + B_ord * s + C_ord) < 0` for every part size `s ≥ 3`,
   - Exact rational density `(m - D) / m`.
-/

@[expose] public section

namespace FractionalCliqueThreshold

open Finset BigOperators

section RuleBAlgebra

/-- Repeat structure of an allowed `q`-clique in a Rule-B blow-up `H_s` of `B₀ ⊔ E_t`:
forbidding `(4)` and `(2,2)` forces at most one repeated label class, with multiplicity `2` or `3`,
located either in `B₀` or in `E_t`. -/
inductive RuleBRepMode
  | noRep
  | repIn2
  | repIn3
  | repExt2
  | repExt3
  deriving DecidableEq, Repr

/-- Exhaustive list of all 5 Rule-B repeat modes. -/
def allRuleBRepModes : List RuleBRepMode :=
  [.noRep, .repIn2, .repIn3, .repExt2, .repExt3]

private lemma mem_allRuleBRepModes (mode : RuleBRepMode) : mode ∈ allRuleBRepModes := by
  cases mode <;> simp [allRuleBRepModes]

/-- Validity predicate for a Rule-B `q`-clique profile `(k_in, mode)` in a blow-up of `B₀ ⊔ E_t`
with `|V(B₀)| = m0`, `t` isolated labels, and `α(B₀) ≤ alpha0`. -/
def IsValidRuleBProfile (q m0 t alpha0 k_in : ℕ) (mode : RuleBRepMode) : Prop :=
  k_in ≤ q ∧
  match mode with
  | .noRep => k_in ≤ min m0 alpha0 ∧ q - k_in ≤ t
  | .repIn2 => 2 ≤ k_in ∧ k_in - 1 ≤ min m0 alpha0 ∧ q - k_in ≤ t
  | .repIn3 => 3 ≤ k_in ∧ k_in - 2 ≤ min m0 alpha0 ∧ q - k_in ≤ t
  | .repExt2 => 2 ≤ q - k_in ∧ k_in ≤ min m0 alpha0 ∧ q - k_in - 1 ≤ t
  | .repExt3 => 3 ≤ q - k_in ∧ k_in ≤ min m0 alpha0 ∧ q - k_in - 2 ≤ t

/-- Decidable Boolean test for `IsValidRuleBProfile`. -/
def isValidRuleBProfileBool (q m0 t alpha0 k_in : ℕ) (mode : RuleBRepMode) : Bool :=
  let k_ext := q - k_in
  let cap := min m0 alpha0
  decide (k_in ≤ q) &&
  match mode with
  | .noRep => decide (k_in ≤ cap) && decide (k_ext ≤ t)
  | .repIn2 => decide (2 ≤ k_in) && decide (k_in - 1 ≤ cap) && decide (k_ext ≤ t)
  | .repIn3 => decide (3 ≤ k_in) && decide (k_in - 2 ≤ cap) && decide (k_ext ≤ t)
  | .repExt2 => decide (2 ≤ k_ext) && decide (k_in ≤ cap) && decide (k_ext - 1 ≤ t)
  | .repExt3 => decide (3 ≤ k_ext) && decide (k_in ≤ cap) && decide (k_ext - 2 ≤ t)

private lemma isValidRuleBProfileBool_eq_true_iff (q m0 t alpha0 k_in : ℕ) (mode : RuleBRepMode) :
    isValidRuleBProfileBool q m0 t alpha0 k_in mode = true ↔
      IsValidRuleBProfile q m0 t alpha0 k_in mode := by
  cases mode <;> simp [isValidRuleBProfileBool, IsValidRuleBProfile, and_assoc]

/-- The 15-tuple of unordered 4-edge class counts induced by a Rule-B `q`-clique with `k_in`
vertices in `B₀`, `k_ext = q - k_in` vertices in `E_t`, and repeat mode `mode`:
- classes `0..4`: `(1,1,1,1)` with `4, 3, 2, 1, 0` labels in `B₀`,
- classes `5..7`: `(2,1,1)` with duplicated label in `B₀` and `2, 1, 0` singleton labels in `B₀`,
- classes `8..10`: `(2,1,1)` with duplicated label in `E_t` and `2, 1, 0` singleton labels in `B₀`,
- classes `11..12`: `(3,1)` with tripled label in `B₀` and singleton in `B₀` / `E_t`,
- classes `13..14`: `(3,1)` with tripled label in `E_t` and singleton in `B₀` / `E_t`. -/
def profileCountsR4 (q k_in : ℕ) (mode : RuleBRepMode) : Fin 15 → ℕ :=
  let k_ext := q - k_in
  match mode with
  | .noRep =>
    ![k_in.choose 4,
      k_in.choose 3 * k_ext,
      k_in.choose 2 * k_ext.choose 2,
      k_in * k_ext.choose 3,
      k_ext.choose 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .repIn2 =>
    let u := k_in - 2
    let b := k_ext
    ![u.choose 4 + 2 * u.choose 3,
      (u.choose 3 + 2 * u.choose 2) * b,
      (u.choose 2 + 2 * u) * b.choose 2,
      (u + 2) * b.choose 3,
      b.choose 4,
      u.choose 2, u * b, b.choose 2,
      0, 0, 0, 0, 0, 0, 0]
  | .repIn3 =>
    let u := k_in - 3
    let b := k_ext
    ![u.choose 4 + 3 * u.choose 3,
      (u.choose 3 + 3 * u.choose 2) * b,
      (u.choose 2 + 3 * u) * b.choose 2,
      (u + 3) * b.choose 3,
      b.choose 4,
      3 * u.choose 2, 3 * u * b, 3 * b.choose 2,
      0, 0, 0, u, b, 0, 0]
  | .repExt2 =>
    let a := k_in
    let v := k_ext - 2
    ![a.choose 4,
      a.choose 3 * (v + 2),
      a.choose 2 * (v.choose 2 + 2 * v),
      a * (v.choose 3 + 2 * v.choose 2),
      v.choose 4 + 2 * v.choose 3,
      0, 0, 0,
      a.choose 2, a * v, v.choose 2,
      0, 0, 0, 0]
  | .repExt3 =>
    let a := k_in
    let v := k_ext - 3
    ![a.choose 4,
      a.choose 3 * (v + 3),
      a.choose 2 * (v.choose 2 + 3 * v),
      a * (v.choose 3 + 3 * v.choose 2),
      v.choose 4 + 3 * v.choose 3,
      0, 0, 0,
      3 * a.choose 2, 3 * a * v, 3 * v.choose 2,
      0, 0, a, v]

/-- Weighted integer inner product of a 15-type Rule-B profile with a dual vector `y15`. -/
def profileDotR4 (q k_in : ℕ) (mode : RuleBRepMode) (y15 : Fin 15 → ℤ) : ℤ :=
  ∑ i : Fin 15, ((profileCountsR4 q k_in mode i : ℕ) : ℤ) * y15 i

private lemma vandermonde_choose_two_r4 (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, Nat.choose_succ_succ (a + k) 1, Nat.choose_succ_succ k 1]
    simp only [Nat.choose_one_right]
    nlinarith

private lemma vandermonde_choose_three_r4 (a b : ℕ) :
    (a + b).choose 3 = a.choose 3 + a.choose 2 * b + a * b.choose 2 + b.choose 3 := by
  induction b with
  | zero => simp
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, Nat.choose_succ_succ (a + k) 2, Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1]
    have h2 := vandermonde_choose_two_r4 a k
    simp only [Nat.choose_one_right]
    nlinarith

private lemma vandermonde_choose_four_r4 (a b : ℕ) :
    (a + b).choose 4 =
      a.choose 4 + a.choose 3 * b + a.choose 2 * b.choose 2 + a * b.choose 3 + b.choose 4 := by
  induction b with
  | zero => simp
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, Nat.choose_succ_succ (a + k) 3, Nat.choose_succ_succ k 3,
      Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1]
    have h3 := vandermonde_choose_three_r4 a k
    have h2 := vandermonde_choose_two_r4 a k
    simp only [Nat.choose_one_right]
    nlinarith

private lemma choose4_add_two (n : ℕ) :
    (n + 2).choose 4 = n.choose 4 + 2 * n.choose 3 + n.choose 2 := by
  have h := vandermonde_choose_four_r4 n 2
  have hc1 : (2 : ℕ).choose 2 = 1 := by decide
  have hc2 : (2 : ℕ).choose 3 = 0 := by decide
  have hc3 : (2 : ℕ).choose 4 = 0 := by decide
  rw [hc1, hc2, hc3] at h
  linarith

private lemma choose4_add_three (n : ℕ) :
    (n + 3).choose 4 = n.choose 4 + 3 * n.choose 3 + 3 * n.choose 2 + n := by
  have h := vandermonde_choose_four_r4 n 3
  have hc1 : (3 : ℕ).choose 2 = 3 := by decide
  have hc2 : (3 : ℕ).choose 3 = 1 := by decide
  have hc3 : (3 : ℕ).choose 4 = 0 := by decide
  rw [hc1, hc2, hc3] at h
  linarith

/-- Exact Vandermonde partition identity for Rule-B 4-uniform profiles: for every valid
`(q, k_in, mode)`, the 15 class counts sum to `q.choose 4`. -/
theorem profileCountsR4_sum_eq_choose4 (q m0 t alpha0 k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile q m0 t alpha0 k_in mode) :
    ∑ i : Fin 15, profileCountsR4 q k_in mode i = q.choose 4 := by
  rcases hvalid with ⟨hk, hmode⟩
  have hsum15 : ∀ f : Fin 15 → ℕ, ∑ i : Fin 15, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
    intro f
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum15]
  cases mode with
  | noRep =>
    have hq : k_in + (q - k_in) = q := by omega
    have hv := vandermonde_choose_four_r4 k_in (q - k_in)
    rw [hq] at hv
    simp only [profileCountsR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  | repIn2 =>
    have h2 : 2 ≤ k_in := hmode.1
    have hq : (k_in - 2) + (q - k_in) + 2 = q := by omega
    have hv4 := vandermonde_choose_four_r4 (k_in - 2) (q - k_in)
    have hv3 := vandermonde_choose_three_r4 (k_in - 2) (q - k_in)
    have hv2 := vandermonde_choose_two_r4 (k_in - 2) (q - k_in)
    have ha2 := choose4_add_two ((k_in - 2) + (q - k_in))
    rw [hq] at ha2
    simp only [profileCountsR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  | repIn3 =>
    have h3 : 3 ≤ k_in := hmode.1
    have hq : (k_in - 3) + (q - k_in) + 3 = q := by omega
    have hv4 := vandermonde_choose_four_r4 (k_in - 3) (q - k_in)
    have hv3 := vandermonde_choose_three_r4 (k_in - 3) (q - k_in)
    have hv2 := vandermonde_choose_two_r4 (k_in - 3) (q - k_in)
    have ha3 := choose4_add_three ((k_in - 3) + (q - k_in))
    rw [hq] at ha3
    simp only [profileCountsR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  | repExt2 =>
    have h2 : 2 ≤ q - k_in := hmode.1
    have hq : k_in + (q - k_in - 2) + 2 = q := by omega
    have hv4 := vandermonde_choose_four_r4 k_in (q - k_in - 2)
    have hv3 := vandermonde_choose_three_r4 k_in (q - k_in - 2)
    have hv2 := vandermonde_choose_two_r4 k_in (q - k_in - 2)
    have ha2 := choose4_add_two (k_in + (q - k_in - 2))
    rw [hq] at ha2
    simp only [profileCountsR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  | repExt3 =>
    have h3 : 3 ≤ q - k_in := hmode.1
    have hq : k_in + (q - k_in - 3) + 3 = q := by omega
    have hv4 := vandermonde_choose_four_r4 k_in (q - k_in - 3)
    have hv3 := vandermonde_choose_three_r4 k_in (q - k_in - 3)
    have hv2 := vandermonde_choose_two_r4 k_in (q - k_in - 3)
    have ha3 := choose4_add_three (k_in + (q - k_in - 3))
    rw [hq] at ha3
    simp only [profileCountsR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith

/-- Decidable check that every valid Rule-B profile `(k_in, mode)` for `(q, m0, t, alpha0)`
has nonnegative inner product with `y15`. -/
def allProfilesR4Nonneg (q m0 t alpha0 : ℕ) (y15 : Fin 15 → ℤ) : Bool :=
  (List.range (q + 1)).all fun k_in =>
    allRuleBRepModes.all fun mode =>
      if isValidRuleBProfileBool q m0 t alpha0 k_in mode then
        decide (0 ≤ profileDotR4 q k_in mode y15)
      else true

/-- Soundness of `allProfilesR4Nonneg`: if it returns `true`, then every valid Rule-B profile
satisfies `0 ≤ profileDotR4 q k_in mode y15`. -/
theorem profileDotR4_nonneg_of_allProfilesR4Nonneg
    {q m0 t alpha0 : ℕ} {y15 : Fin 15 → ℤ}
    (h : allProfilesR4Nonneg q m0 t alpha0 y15 = true)
    (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile q m0 t alpha0 k_in mode) :
    0 ≤ profileDotR4 q k_in mode y15 := by
  unfold allProfilesR4Nonneg at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hstep := h k_in (by have := hvalid.1; omega) mode (mem_allRuleBRepModes mode)
  have hbool : isValidRuleBProfileBool q m0 t alpha0 k_in mode = true :=
    (isValidRuleBProfileBool_eq_true_iff q m0 t alpha0 k_in mode).mpr hvalid
  simp only [hbool, ite_true, decide_eq_true_eq] at hstep
  exact hstep

/-- Exact label-pattern multiplicity `N_type[i]` for each of the 15 allowed 4-edge classes
in the Rule-B blow-up of `B₀ ⊔ E_t` (where `|V(B₀)| = m0`, `|B₀| = eB0`). -/
def r4ClassCount (m0 t eB0 : ℕ) : Fin 15 → ℕ :=
  ![m0.choose 4 - eB0,
    m0.choose 3 * t,
    m0.choose 2 * t.choose 2,
    m0 * t.choose 3,
    t.choose 4,
    m0 * (m0 - 1).choose 2,
    m0 * (m0 - 1) * t,
    m0 * t.choose 2,
    t * m0.choose 2,
    t * (t - 1) * m0,
    t * (t - 1).choose 2,
    m0 * (m0 - 1),
    m0 * t,
    t * m0,
    t * (t - 1)]

/-- Leading `s^4` coefficient `A_ord` of `24 * ∑_{e ∈ E(H_s)} y(e)`. -/
def r4PolyA (m0 t eB0 : ℕ) (y15 : Fin 15 → ℤ) : ℤ :=
  ∑ i : Fin 15,
    (if i.val < 5 then (24 : ℤ) else if i.val < 11 then 12 else 4) *
      ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) * y15 i

/-- Cubic `s^3` coefficient `B_ord` of `24 * ∑_{e ∈ E(H_s)} y(e)`. -/
def r4PolyB (m0 t eB0 : ℕ) (y15 : Fin 15 → ℤ) : ℤ :=
  ∑ i : Fin 15,
    (if i.val < 5 then (0 : ℤ) else -12) *
      ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) * y15 i

/-- Quadratic `s^2` coefficient `C_ord` of `24 * ∑_{e ∈ E(H_s)} y(e)`. -/
def r4PolyC (m0 t eB0 : ℕ) (y15 : Fin 15 → ℤ) : ℤ :=
  ∑ i : Fin 15,
    (if i.val < 11 then (0 : ℤ) else 8) *
      ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) * y15 i

private lemma two_mul_choose_two_r4 (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma six_mul_choose_three_r4 (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two_r4 k
    rcases k with _ | _ | m
    · decide
    · decide
    · change 6 * ((m + 2).choose 2 + (m + 2).choose 3) = (m + 3) * (m + 2) * (m + 1)
      have h2' : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by simpa using h2
      have ih' : 6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by simpa using ih
      nlinarith

/-- Exact algebraic identity linking the unordered Rule-B blow-up 4-edge dual sum at any part size
`s ≥ 2` to the factored quartic polynomial `s^2 * (A_ord * s^2 + B_ord * s + C_ord)`. -/
theorem fifteenClass_ordered_total_eq (m0 t eB0 s : ℕ) (y15 : Fin 15 → ℤ) (hs : 2 ≤ s) :
    24 * (∑ i : Fin 15,
      ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) *
        (if i.val < 5 then (s : ℤ) ^ 4
         else if i.val < 11 then ((s.choose 2 : ℕ) : ℤ) * (s : ℤ) ^ 2
         else ((s.choose 3 : ℕ) : ℤ) * (s : ℤ)) * y15 i)
    = (s : ℤ) ^ 2 * (r4PolyA m0 t eB0 y15 * (s : ℤ) ^ 2 +
        r4PolyB m0 t eB0 y15 * (s : ℤ) + r4PolyC m0 t eB0 y15) := by
  have h24_ch2 : 24 * ((s.choose 2 : ℕ) : ℤ) = 12 * (s : ℤ) * ((s : ℤ) - 1) := by
    have hnat := two_mul_choose_two_r4 s
    have hs1 : 1 ≤ s := by omega
    zify [hs1] at hnat
    linarith
  have h24_ch3 : 24 * ((s.choose 3 : ℕ) : ℤ) = 4 * (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) - 2) := by
    have hnat := six_mul_choose_three_r4 s
    have hs1 : 1 ≤ s := by omega
    zify [hs1, hs] at hnat
    linarith
  rw [Finset.mul_sum, r4PolyA, r4PolyB, r4PolyC,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h5 : i.val < 5
  · have h11 : i.val < 11 := by omega
    simp only [h5, h11, ite_true]
    ring
  · by_cases h11 : i.val < 11
    · simp only [h5, h11, ite_false, ite_true]
      linear_combination ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) * (s : ℤ) ^ 2 * y15 i * h24_ch2
    · simp only [h5, h11, ite_false]
      linear_combination ((r4ClassCount m0 t eB0 i : ℕ) : ℤ) * (s : ℤ) * y15 i * h24_ch3

/-- Exact finite-`s` negativity criterion for Rule-B 4-uniform blow-ups: if `A_ord < 0`,
`9 * A_ord + 3 * B_ord + C_ord < 0`, and `6 * A_ord + B_ord ≤ 0`, then
`s^2 * (A_ord * s^2 + B_ord * s + C_ord) < 0` for every balanced part size `s ≥ 3`. -/
theorem ordered_target_r4_neg_for_all_s_ge_three (A B C : ℤ)
    (hA : A < 0) (h_val3 : 9 * A + 3 * B + C < 0) (h_deriv3 : 6 * A + B ≤ 0) :
    ∀ s : ℕ, 3 ≤ s → (s : ℤ) ^ 2 * (A * (s : ℤ) ^ 2 + B * (s : ℤ) + C) < 0 := by
  intro s hs
  have hs3 : (3 : ℤ) ≤ (s : ℤ) := by omega
  have h_sq_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by positivity
  have h_quad_neg : A * (s : ℤ) ^ 2 + B * (s : ℤ) + C < 0 := by
    have hd : (0 : ℤ) ≤ (s : ℤ) - 3 := by omega
    have h_ident : A * (s : ℤ) ^ 2 + B * (s : ℤ) + C =
        (9 * A + 3 * B + C) + (6 * A + B) * ((s : ℤ) - 3) + A * ((s : ℤ) - 3) ^ 2 := by ring
    nlinarith [sq_nonneg ((s : ℤ) - 3)]
  exact mul_neg_of_pos_of_neg h_sq_pos h_quad_neg

/-- Rule-B blow-up minimum triple codegree lower bound: if every triple of distinct vertices in the
balanced `s`-blow-up on `N = m * s` vertices misses at most `D * s` completions, then its triple
codegree is at least `N - 3 - D * s = (m - D) * s - 3`. -/
theorem blowup_min_codegree_r4 (m D s miss : ℕ) (hmiss : miss ≤ D * s) :
    (m - D) * s - 3 ≤ m * s - 3 - miss := by
  have h1 : (m - D) * s = m * s - D * s := Nat.sub_mul m D s
  omega

end RuleBAlgebra

section Base4GraphCheckers

/-- Decidable check that a 4-tuple `(a, b, c, d)` is strictly increasing inside `0..m0-1`. -/
def validQuad (m0 : ℕ) (qd : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, b, c, d) := qd
  decide (a < b) && decide (b < c) && decide (c < d) && decide (d < m0)

/-- Decidable check that every quad in `quads` is strictly increasing inside `0..m0-1`. -/
def validQuads (m0 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  quads.all (validQuad m0)

/-- Does a sorted quad `(a, b, c, d)` contain the sorted triple `(x, y, z)`? -/
def quadHasTriple (qd : ℕ × ℕ × ℕ × ℕ) (x y z : ℕ) : Bool :=
  let (a, b, c, d) := qd
  (a == x && b == y && c == z) ||
  (a == x && b == y && d == z) ||
  (a == x && c == y && d == z) ||
  (b == x && c == y && d == z)

/-- Triple codegree of a sorted triple `(x, y, z)` in a list of sorted 4-edges. -/
def tripleCodeg (quads : List (ℕ × ℕ × ℕ × ℕ)) (x y z : ℕ) : ℕ :=
  quads.countP fun qd => quadHasTriple qd x y z

/-- Encode a triple `(x, y, z)` into a single natural number in base `m0`. -/
def encodeTriple (m0 x y z : ℕ) : ℕ :=
  (x * m0 + y) * m0 + z

/-- The 4 encoded triples contained in a quad `(a, b, c, d)`. -/
def quadTripleCodes (m0 : ℕ) (qd : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  let (a, b, c, d) := qd
  [encodeTriple m0 a b c, encodeTriple m0 a b d, encodeTriple m0 a c d, encodeTriple m0 b c d]

/-- Flat list of all `4 * |quads|` encoded incident triples. -/
def allTripleCodes (m0 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ)) : List ℕ :=
  quads.flatMap (quadTripleCodes m0)

/-- Strictly increasing check on a list of natural numbers. -/
def isStrictlySortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySortedNat (b :: rest)

private lemma pairwise_lt_of_isStrictlySortedNat :
    ∀ l : List ℕ, isStrictlySortedNat l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictlySortedNat (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hmem)

private lemma nodup_of_isStrictlySortedNat (l : List ℕ) (h : isStrictlySortedNat l = true) :
    l.Nodup :=
  (pairwise_lt_of_isStrictlySortedNat l h).imp (fun hlt => ne_of_lt hlt)

private lemma count_le_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) :
    l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax
      have hzero : rest.count a = 0 := List.count_eq_zero.mpr h.1
      simp [hzero]
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp [hne, ih h.2]

/-- Pure structurally recursive helper merging `x :: xs` with `ys` given `mxs = mergeNat xs`. -/
def mergeNatAux (x : ℕ) (xs : List ℕ) (mxs : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => x :: xs
  | y :: ys =>
    if x ≤ y then x :: mxs (y :: ys)
    else y :: mergeNatAux x xs mxs ys

/-- Pure structurally recursive merge of two sorted lists of natural numbers. -/
def mergeNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeNatAux x xs (mergeNat xs) ys

private lemma mergeNatAux_perm (x : ℕ) (xs : List ℕ) (mxs : List ℕ → List ℕ)
    (hmxs : ∀ ys, List.Perm (mxs ys) (xs ++ ys)) :
    ∀ ys : List ℕ, List.Perm (mergeNatAux x xs mxs ys) ((x :: xs) ++ ys)
  | [] => by simp [mergeNatAux]
  | y :: ys => by
    simp only [mergeNatAux]
    split_ifs
    · exact List.Perm.cons x (hmxs (y :: ys))
    · have ih := mergeNatAux_perm x xs mxs hmxs ys
      exact (List.Perm.cons y ih).trans List.perm_middle.symm

private lemma mergeNat_perm : ∀ xs ys : List ℕ, List.Perm (mergeNat xs ys) (xs ++ ys)
  | [], ys => by simp [mergeNat]
  | x :: xs, ys => mergeNatAux_perm x xs (mergeNat xs) (mergeNat_perm xs) ys

/-- Merge adjacent pairs of sorted lists. -/
def mergePairsNat : List (List ℕ) → List (List ℕ)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeNat xs ys :: mergePairsNat rest

private lemma mergePairsNat_flatten_perm :
    ∀ xss : List (List ℕ), List.Perm (mergePairsNat xss).flatten xss.flatten
  | [] => by simp [mergePairsNat]
  | [xs] => by simp [mergePairsNat]
  | xs :: ys :: rest => by
    simp only [mergePairsNat, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeNat_perm xs ys).append (mergePairsNat_flatten_perm rest)

/-- Iteratively merge pairs of lists up to `fuel` rounds. -/
def mergeAllNat : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeAllNat fuel (mergePairsNat xss)

private lemma mergeAllNat_perm :
    ∀ (fuel : ℕ) (xss : List (List ℕ)), List.Perm (mergeAllNat fuel xss) xss.flatten
  | _, [] => by simp [mergeAllNat]
  | _, [xs] => by simp [mergeAllNat]
  | 0, xs :: ys :: rest => List.Perm.refl _
  | fuel + 1, xs :: ys :: rest => by
    have h1 := mergeAllNat_perm fuel (mergePairsNat (xs :: ys :: rest))
    have h2 := mergePairsNat_flatten_perm (xs :: ys :: rest)
    simpa [mergeAllNat] using h1.trans h2

/-- Exposed kernel-reducible bottom-up merge sort on `List ℕ` (handles up to `2^16` elements). -/
def mergeSortNat (l : List ℕ) : List ℕ :=
  mergeAllNat 16 (l.map fun x => [x])

private lemma map_singleton_flatten {α : Type*} : ∀ l : List α, (l.map fun x => [x]).flatten = l
  | [] => rfl
  | x :: xs => by simp [map_singleton_flatten xs]

private lemma mergeSortNat_perm (l : List ℕ) : List.Perm (mergeSortNat l) l := by
  unfold mergeSortNat
  simpa [map_singleton_flatten l] using mergeAllNat_perm 16 (l.map fun x => [x])

private lemma tripleCodeg_le_count_allTripleCodes (m0 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ))
    (x y z : ℕ) :
    tripleCodeg quads x y z ≤ (allTripleCodes m0 quads).count (encodeTriple m0 x y z) := by
  induction quads with
  | nil => simp [tripleCodeg, allTripleCodes]
  | cons qd rest ih =>
    rcases qd with ⟨a, b, c, d⟩
    unfold tripleCodeg allTripleCodes at ih ⊢
    simp only [List.countP_cons, List.flatMap_cons, List.count_append]
    by_cases hq : quadHasTriple (a, b, c, d) x y z = true
    · simp only [hq, ↓reduceIte]
      have hmem : encodeTriple m0 x y z ∈ quadTripleCodes m0 (a, b, c, d) := by
        simp only [quadHasTriple, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
        simp only [quadTripleCodes, List.mem_cons, List.not_mem_nil, or_false]
        rcases hq with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; rfl
      have hpos : 1 ≤ (quadTripleCodes m0 (a, b, c, d)).count (encodeTriple m0 x y z) :=
        List.count_pos_iff.mpr hmem
      omega
    · have hqf : quadHasTriple (a, b, c, d) x y z = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

/-- Soundness of the `O(|E| log |E|)` merge-sort triple-codegree certificate: if the merge-sorted
list of all `4 * |quads|` encoded incident triples is strictly increasing, then EVERY triple
`(x, y, z)` has codegree at most `1`. -/
theorem tripleCodeg_le_one_of_mergeSort_strictlySorted (m0 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ))
    (h : isStrictlySortedNat (mergeSortNat (allTripleCodes m0 quads)) = true) :
    ∀ x y z : ℕ, tripleCodeg quads x y z ≤ 1 := by
  have hnodup_sorted : (mergeSortNat (allTripleCodes m0 quads)).Nodup :=
    nodup_of_isStrictlySortedNat _ h
  have hnodup : (allTripleCodes m0 quads).Nodup :=
    (mergeSortNat_perm (allTripleCodes m0 quads)).nodup_iff.mp hnodup_sorted
  intro x y z
  exact le_trans (tripleCodeg_le_count_allTripleCodes m0 quads x y z)
    (count_le_one_of_nodup hnodup _)

/-- Strict lexicographic order on 4-tuples of natural numbers. -/
def quadLt (p q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a1, b1, c1, d1) := p
  let (a2, b2, c2, d2) := q
  decide (a1 < a2) ||
  (a1 == a2 && (decide (b1 < b2) ||
    (b1 == b2 && (decide (c1 < c2) || (c1 == c2 && decide (d1 < d2))))))

private lemma quadLt_trans {p q r : ℕ × ℕ × ℕ × ℕ}
    (h1 : quadLt p q = true) (h2 : quadLt q r = true) : quadLt p r = true := by
  rcases p with ⟨a1, b1, c1, d1⟩
  rcases q with ⟨a2, b2, c2, d2⟩
  rcases r with ⟨a3, b3, c3, d3⟩
  simp only [quadLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  omega

private lemma quadLt_ne {p q : ℕ × ℕ × ℕ × ℕ} (h : quadLt p q = true) : p ≠ q := by
  rcases p with ⟨a1, b1, c1, d1⟩
  rcases q with ⟨a2, b2, c2, d2⟩
  simp only [quadLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro heq
  rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
  rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
  omega

/-- Strictly lexicographically increasing check on a list of quads. -/
def isStrictlySortedQuads : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => quadLt p q && isStrictlySortedQuads (q :: rest)

private lemma pairwise_quadLt_of_isStrictlySortedQuads :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), isStrictlySortedQuads l = true → l.Pairwise (fun p q => quadLt p q = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: rest, h => by
    simp only [isStrictlySortedQuads, Bool.and_eq_true] at h
    have ih := pairwise_quadLt_of_isStrictlySortedQuads (q :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact quadLt_trans h.1 (ih.1 x hmem)

private lemma nodup_of_isStrictlySortedQuads (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : isStrictlySortedQuads l = true) : l.Nodup :=
  (pairwise_quadLt_of_isStrictlySortedQuads l h).imp (fun hlt => quadLt_ne hlt)

/-- Decidable check that every quad `(a, b, c, d)` lies in the affine plane system `AG(d, 2)`,
i.e. satisfies `a ^^^ b ^^^ c ^^^ d = 0`. -/
def allQuadsXorZero (quads : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  quads.all fun (a, b, c, d) => (a ^^^ b ^^^ c ^^^ d) == 0

/-- Insert a fourth vertex `w` into a sorted triple `(x, y, z)` in ascending order. -/
def insertSorted4 (x y z w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if w < x then (w, x, y, z)
  else if w < y then (x, w, y, z)
  else if w < z then (x, y, w, z)
  else (x, y, z, w)

private lemma xor_fourth_of_xor_zero (a b c d : ℕ) (h : a ^^^ b ^^^ c ^^^ d = 0) :
    d = a ^^^ b ^^^ c ∧ c = a ^^^ b ^^^ d ∧ b = a ^^^ c ^^^ d ∧ a = b ^^^ c ^^^ d := by
  have hd : d = a ^^^ b ^^^ c := by
    calc d = 0 ^^^ d := (Nat.zero_xor d).symm
      _ = (a ^^^ b ^^^ c ^^^ d) ^^^ d := by rw [h]
      _ = a ^^^ b ^^^ c ^^^ (d ^^^ d) := by rw [Nat.xor_assoc]
      _ = a ^^^ b ^^^ c := by rw [Nat.xor_self, Nat.xor_zero]
  have hc : c = a ^^^ b ^^^ d := by
    rw [hd]
    calc c = c ^^^ 0 := (Nat.xor_zero c).symm
      _ = c ^^^ ((a ^^^ b) ^^^ (a ^^^ b)) := by rw [Nat.xor_self]
      _ = a ^^^ b ^^^ (a ^^^ b ^^^ c) := by
        rw [Nat.xor_comm c, Nat.xor_assoc]
  have hb : b = a ^^^ c ^^^ d := by
    rw [hd]
    calc b = (a ^^^ a) ^^^ b ^^^ (c ^^^ c) := by
          rw [Nat.xor_self, Nat.zero_xor, Nat.xor_self, Nat.xor_zero]
      _ = a ^^^ c ^^^ (a ^^^ b ^^^ c) := by ac_rfl
  have ha : a = b ^^^ c ^^^ d := by
    rw [hd]
    calc a = a ^^^ (b ^^^ b) ^^^ (c ^^^ c) := by
          rw [Nat.xor_self, Nat.xor_zero, Nat.xor_self, Nat.xor_zero]
      _ = b ^^^ c ^^^ (a ^^^ b ^^^ c) := by ac_rfl
  exact ⟨hd, hc, hb, ha⟩

private lemma quad_eq_insertSorted4_of_xor_zero {m0 : ℕ} {qd : ℕ × ℕ × ℕ × ℕ} {x y z : ℕ}
    (hv : validQuad m0 qd = true)
    (hxor : (qd.1 ^^^ qd.2.1 ^^^ qd.2.2.1 ^^^ qd.2.2.2) = 0)
    (ht : quadHasTriple qd x y z = true) :
    qd = insertSorted4 x y z (x ^^^ y ^^^ z) := by
  rcases qd with ⟨a, b, c, d⟩
  simp only [validQuad, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hab, hbc⟩, hcd⟩, _⟩
  obtain ⟨hd, hc, hb, ha⟩ := xor_fourth_of_xor_zero a b c d hxor
  simp only [quadHasTriple, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rcases ht with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
  · rw [← hd]
    have h1 : ¬ d < a := by omega
    have h2 : ¬ d < b := by omega
    have h3 : ¬ d < c := by omega
    simp [insertSorted4, h1, h2, h3]
  · rw [← hc]
    have h1 : ¬ c < a := by omega
    have h2 : ¬ c < b := by omega
    simp [insertSorted4, h1, h2, hcd]
  · rw [← hb]
    have h1 : ¬ b < a := by omega
    simp [insertSorted4, h1, hbc]
  · rw [← ha]
    simp [insertSorted4, hab]

private lemma countP_le_count_of_unique {α : Type*} [DecidableEq α]
    (l : List α) (p : α → Bool) (q0 : α) (h : ∀ a ∈ l, p a = true → a = q0) :
    l.countP p ≤ l.count q0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.countP_cons, List.count_cons]
    by_cases hp : p a = true
    · have ha : a = q0 := h a (List.mem_cons_self ..) hp
      subst ha
      simp only [hp, ↓reduceIte, beq_self_eq_true]
      omega
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Soundness of the `O(|E|)` affine-plane `AG(d, 2)` triple-codegree certificate:
any strictly sorted list of valid quads satisfying `a ^^^ b ^^^ c ^^^ d = 0` has triple codegree
at most `1` on EVERY triple `(x, y, z)`. -/
theorem tripleCodeg_le_one_of_xorZero (m0 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : validQuads m0 quads = true)
    (hsorted : isStrictlySortedQuads quads = true)
    (hxor : allQuadsXorZero quads = true) :
    ∀ x y z : ℕ, tripleCodeg quads x y z ≤ 1 := by
  have hnodup : quads.Nodup := nodup_of_isStrictlySortedQuads quads hsorted
  intro x y z
  have huniq : ∀ qd ∈ quads, quadHasTriple qd x y z = true →
      qd = insertSorted4 x y z (x ^^^ y ^^^ z) := by
    intro qd hmem ht
    have hv : validQuad m0 qd = true := (List.all_eq_true.mp hvalid) qd hmem
    have hx : (qd.1 ^^^ qd.2.1 ^^^ qd.2.2.1 ^^^ qd.2.2.2) = 0 := by
      have hx' := (List.all_eq_true.mp hxor) qd hmem
      rcases qd with ⟨a, b, c, d⟩
      simpa using hx'
    exact quad_eq_insertSorted4_of_xor_zero hv hx ht
  exact le_trans (countP_le_count_of_unique quads _ _ huniq) (count_le_one_of_nodup hnodup _)

/-- Witness that some triple attains codegree `1` whenever `quads` contains at least one quad
and every triple has codegree at most `1`. -/
theorem exists_tripleCodeg_one_of_mem {quads : List (ℕ × ℕ × ℕ × ℕ)} {a b c d : ℕ}
    (hmem : (a, b, c, d) ∈ quads)
    (hle : ∀ x y z : ℕ, tripleCodeg quads x y z ≤ 1) :
    ∃ x y z : ℕ, tripleCodeg quads x y z = 1 := by
  refine ⟨a, b, c, ?_⟩
  have h1 := hle a b c
  have h2 : 1 ≤ tripleCodeg quads a b c := by
    rw [tripleCodeg]
    exact List.countP_pos_iff.mpr ⟨(a, b, c, d), hmem, by simp [quadHasTriple]⟩
  omega

end Base4GraphCheckers

section Base4Graphs
/-- Base 4-graph `AG(3,2) = SQS(8)` on `8` vertices (`14` quads, `D = 1`, `alpha0 = 4`). -/
def sqs8Quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7), (0, 2, 4, 6), (0, 2, 5, 7), (0, 3, 4, 7), (0, 3, 5, 6), (1, 2, 4, 7), (1, 2, 5, 6), (1, 3, 4, 6), (1, 3, 5, 7), (2, 3, 4, 5), (2, 3, 6, 7), (4, 5, 6, 7)]

theorem sqs8_card : sqs8Quads.length = 14 := by decide
theorem sqs8_valid : validQuads 8 sqs8Quads = true := by decide +kernel
theorem sqs8_sorted_bool : isStrictlySortedQuads sqs8Quads = true := by decide +kernel
theorem sqs8_xorZero_bool : allQuadsXorZero sqs8Quads = true := by decide +kernel
theorem sqs8_tripleCodeg_le_one : ∀ x y z : ℕ, tripleCodeg sqs8Quads x y z ≤ 1 :=
  tripleCodeg_le_one_of_xorZero 8 sqs8Quads sqs8_valid sqs8_sorted_bool sqs8_xorZero_bool
theorem sqs8_exists_tripleCodeg_one : ∃ x y z : ℕ, tripleCodeg sqs8Quads x y z = 1 :=
  exists_tripleCodeg_one_of_mem (a := 0) (b := 1) (c := 2) (d := 3) (by decide) sqs8_tripleCodeg_le_one

/-- Base 4-graph `MaxPack(12)` on `12` vertices (`51` quads, `D = 1`, `alpha0 = 5`). -/
def maxPack12Quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 6), (0, 1, 5, 7), (0, 1, 8, 10), (0, 1, 9, 11), (0, 2, 3, 5), (0, 2, 4, 10), (0, 2, 7, 11), (0, 2, 8, 9), (0, 3, 4, 9), (0, 3, 6, 10), (0, 3, 7, 8), (0, 4, 5, 8), (0, 4, 6, 7), (0, 5, 6, 9), (0, 5, 10, 11), (0, 6, 8, 11), (0, 7, 9, 10), (1, 2, 3, 8), (1, 2, 4, 5), (1, 2, 7, 9), (1, 2, 10, 11), (1, 3, 4, 11), (1, 3, 5, 6), (1, 3, 7, 10), (1, 4, 6, 10), (1, 4, 7, 8), (1, 5, 8, 11), (1, 5, 9, 10), (1, 6, 7, 11), (1, 6, 8, 9), (2, 3, 4, 7), (2, 3, 6, 11), (2, 3, 9, 10), (2, 4, 6, 9), (2, 4, 8, 11), (2, 5, 6, 8), (2, 5, 9, 11), (2, 7, 8, 10), (3, 4, 5, 10), (3, 4, 6, 8), (3, 5, 7, 11), (3, 5, 8, 9), (3, 6, 7, 9), (3, 8, 10, 11), (4, 5, 6, 11), (4, 5, 7, 9), (4, 7, 10, 11), (4, 8, 9, 10), (5, 6, 7, 10), (6, 9, 10, 11), (7, 8, 9, 11)]

theorem maxPack12_card : maxPack12Quads.length = 51 := by decide
theorem maxPack12_valid : validQuads 12 maxPack12Quads = true := by decide +kernel
theorem maxPack12_triples_strictlySorted :
    isStrictlySortedNat (mergeSortNat (allTripleCodes 12 maxPack12Quads)) = true := by
  decide +kernel
theorem maxPack12_tripleCodeg_le_one : ∀ x y z : ℕ, tripleCodeg maxPack12Quads x y z ≤ 1 :=
  tripleCodeg_le_one_of_mergeSort_strictlySorted 12 maxPack12Quads maxPack12_triples_strictlySorted
theorem maxPack12_exists_tripleCodeg_one : ∃ x y z : ℕ, tripleCodeg maxPack12Quads x y z = 1 :=
  exists_tripleCodeg_one_of_mem (a := 0) (b := 1) (c := 2) (d := 6) (by decide) maxPack12_tripleCodeg_le_one

/-- Base 4-graph `PSL(2,19) SQS(20)` on `20` vertices (`285` quads, `D = 1`, `alpha0 = 6`). -/
def sqs20Quads_chunk0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 1, 2, 15), (0, 1, 3, 10), (0, 1, 4, 7), (0, 1, 5, 16), (0, 1, 6, 11), (0, 1, 8, 19), (0, 1, 9, 13), (0, 1, 12, 17), (0, 1, 14, 18), (0, 2, 3, 14),
  (0, 2, 4, 12), (0, 2, 5, 19), (0, 2, 6, 16), (0, 2, 7, 13), (0, 2, 8, 11), (0, 2, 9, 18), (0, 2, 10, 17), (0, 3, 4, 8), (0, 3, 5, 9), (0, 3, 6, 18),
  (0, 3, 7, 12), (0, 3, 11, 13), (0, 3, 15, 16), (0, 3, 17, 19), (0, 4, 5, 6), (0, 4, 9, 16), (0, 4, 10, 11), (0, 4, 13, 19), (0, 4, 14, 17), (0, 4, 15, 18),
  (0, 5, 7, 8), (0, 5, 10, 18), (0, 5, 11, 17), (0, 5, 12, 15), (0, 5, 13, 14), (0, 6, 7, 15), (0, 6, 8, 13), (0, 6, 9, 17), (0, 6, 10, 19), (0, 6, 12, 14),
  (0, 7, 9, 11), (0, 7, 10, 14), (0, 7, 16, 17), (0, 7, 18, 19), (0, 8, 9, 14), (0, 8, 10, 16), (0, 8, 12, 18), (0, 8, 15, 17), (0, 9, 10, 12), (0, 9, 15, 19),
  (0, 10, 13, 15), (0, 11, 12, 19), (0, 11, 14, 15), (0, 11, 16, 18), (0, 12, 13, 16), (0, 13, 17, 18), (0, 14, 16, 19), (1, 2, 3, 16), (1, 2, 4, 11), (1, 2, 5, 8),
  (1, 2, 6, 17), (1, 2, 7, 12), (1, 2, 9, 19), (1, 2, 10, 14), (1, 2, 13, 18), (1, 3, 4, 15), (1, 3, 5, 13), (1, 3, 6, 19), (1, 3, 7, 17), (1, 3, 8, 14),
  (1, 3, 9, 12), (1, 3, 11, 18), (1, 4, 5, 9), (1, 4, 6, 10), (1, 4, 8, 13), (1, 4, 12, 14), (1, 4, 16, 17), (1, 4, 18, 19), (1, 5, 6, 7), (1, 5, 10, 17),
  (1, 5, 11, 12), (1, 5, 14, 19), (1, 5, 15, 18), (1, 6, 8, 9), (1, 6, 12, 18), (1, 6, 13, 16), (1, 6, 14, 15), (1, 7, 8, 16), (1, 7, 9, 14), (1, 7, 10, 18),
  (1, 7, 11, 19), (1, 7, 13, 15), (1, 8, 10, 12), (1, 8, 11, 15), (1, 8, 17, 18), (1, 9, 10, 15), (1, 9, 11, 17), (1, 9, 16, 18), (1, 10, 11, 13), (1, 10, 16, 19)
]

def sqs20Quads_chunk1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1, 11, 14, 16), (1, 12, 13, 19), (1, 12, 15, 16), (1, 13, 14, 17), (1, 15, 17, 19), (2, 3, 4, 17), (2, 3, 5, 12), (2, 3, 6, 9), (2, 3, 7, 18), (2, 3, 8, 13),
  (2, 3, 10, 19), (2, 3, 11, 15), (2, 4, 5, 16), (2, 4, 6, 14), (2, 4, 7, 19), (2, 4, 8, 18), (2, 4, 9, 15), (2, 4, 10, 13), (2, 5, 6, 10), (2, 5, 7, 11),
  (2, 5, 9, 14), (2, 5, 13, 15), (2, 5, 17, 18), (2, 6, 7, 8), (2, 6, 11, 18), (2, 6, 12, 13), (2, 6, 15, 19), (2, 7, 9, 10), (2, 7, 14, 17), (2, 7, 15, 16),
  (2, 8, 9, 17), (2, 8, 10, 15), (2, 8, 12, 19), (2, 8, 14, 16), (2, 9, 11, 13), (2, 9, 12, 16), (2, 10, 11, 16), (2, 10, 12, 18), (2, 11, 12, 14), (2, 11, 17, 19),
  (2, 12, 15, 17), (2, 13, 14, 19), (2, 13, 16, 17), (2, 14, 15, 18), (2, 16, 18, 19), (3, 4, 5, 18), (3, 4, 6, 13), (3, 4, 7, 10), (3, 4, 9, 14), (3, 4, 11, 19),
  (3, 4, 12, 16), (3, 5, 6, 17), (3, 5, 7, 15), (3, 5, 8, 19), (3, 5, 10, 16), (3, 5, 11, 14), (3, 6, 7, 11), (3, 6, 8, 12), (3, 6, 10, 15), (3, 6, 14, 16),
  (3, 7, 8, 9), (3, 7, 13, 14), (3, 7, 16, 19), (3, 8, 10, 11), (3, 8, 15, 18), (3, 8, 16, 17), (3, 9, 10, 18), (3, 9, 11, 16), (3, 9, 13, 19), (3, 9, 15, 17),
  (3, 10, 12, 14), (3, 10, 13, 17), (3, 11, 12, 17), (3, 12, 13, 15), (3, 12, 18, 19), (3, 13, 16, 18), (3, 14, 15, 19), (3, 14, 17, 18), (4, 5, 7, 14), (4, 5, 8, 11),
  (4, 5, 10, 15), (4, 5, 12, 19), (4, 5, 13, 17), (4, 6, 7, 18), (4, 6, 8, 16), (4, 6, 9, 19), (4, 6, 11, 17), (4, 6, 12, 15), (4, 7, 8, 12), (4, 7, 9, 13),
  (4, 7, 11, 16), (4, 7, 15, 17), (4, 8, 9, 10), (4, 8, 14, 15), (4, 8, 17, 19), (4, 9, 11, 12), (4, 9, 17, 18), (4, 10, 12, 17), (4, 10, 14, 19), (4, 10, 16, 18)
]

def sqs20Quads_chunk2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4, 11, 13, 15), (4, 11, 14, 18), (4, 12, 13, 18), (4, 13, 14, 16), (4, 15, 16, 19), (5, 6, 8, 15), (5, 6, 9, 12), (5, 6, 11, 16), (5, 6, 13, 19), (5, 6, 14, 18),
  (5, 7, 9, 17), (5, 7, 10, 19), (5, 7, 12, 18), (5, 7, 13, 16), (5, 8, 9, 13), (5, 8, 10, 14), (5, 8, 12, 17), (5, 8, 16, 18), (5, 9, 10, 11), (5, 9, 15, 16),
  (5, 9, 18, 19), (5, 10, 12, 13), (5, 11, 13, 18), (5, 11, 15, 19), (5, 12, 14, 16), (5, 14, 15, 17), (5, 16, 17, 19), (6, 7, 9, 16), (6, 7, 10, 13), (6, 7, 12, 17),
  (6, 7, 14, 19), (6, 8, 10, 18), (6, 8, 11, 19), (6, 8, 14, 17), (6, 9, 10, 14), (6, 9, 11, 15), (6, 9, 13, 18), (6, 10, 11, 12), (6, 10, 16, 17), (6, 11, 13, 14),
  (6, 12, 16, 19), (6, 13, 15, 17), (6, 15, 16, 18), (6, 17, 18, 19), (7, 8, 10, 17), (7, 8, 11, 14), (7, 8, 13, 18), (7, 8, 15, 19), (7, 9, 12, 19), (7, 9, 15, 18),
  (7, 10, 11, 15), (7, 10, 12, 16), (7, 11, 12, 13), (7, 11, 17, 18), (7, 12, 14, 15), (7, 13, 17, 19), (7, 14, 16, 18), (8, 9, 11, 18), (8, 9, 12, 15), (8, 9, 16, 19),
  (8, 10, 13, 19), (8, 11, 12, 16), (8, 11, 13, 17), (8, 12, 13, 14), (8, 13, 15, 16), (8, 14, 18, 19), (9, 10, 13, 16), (9, 10, 17, 19), (9, 11, 14, 19), (9, 12, 13, 17),
  (9, 12, 14, 18), (9, 13, 14, 15), (9, 14, 16, 17), (10, 11, 14, 17), (10, 11, 18, 19), (10, 12, 15, 19), (10, 13, 14, 18), (10, 14, 15, 16), (10, 15, 17, 18), (11, 12, 15, 18),
  (11, 13, 16, 19), (11, 15, 16, 17), (12, 14, 17, 19), (12, 16, 17, 18), (13, 15, 18, 19)
]

def sqs20Quads : List (ℕ × ℕ × ℕ × ℕ) :=
  List.flatten [sqs20Quads_chunk0, sqs20Quads_chunk1, sqs20Quads_chunk2]

theorem sqs20_card : sqs20Quads.length = 285 := by decide +kernel
theorem sqs20_valid : validQuads 20 sqs20Quads = true := by decide +kernel
theorem sqs20_triples_strictlySorted :
    isStrictlySortedNat (mergeSortNat (allTripleCodes 20 sqs20Quads)) = true := by
  decide +kernel
theorem sqs20_tripleCodeg_le_one : ∀ x y z : ℕ, tripleCodeg sqs20Quads x y z ≤ 1 :=
  tripleCodeg_le_one_of_mergeSort_strictlySorted 20 sqs20Quads sqs20_triples_strictlySorted
theorem sqs20_exists_tripleCodeg_one : ∃ x y z : ℕ, tripleCodeg sqs20Quads x y z = 1 :=
  exists_tripleCodeg_one_of_mem (a := 0) (b := 1) (c := 2) (d := 15) (by decide) sqs20_tripleCodeg_le_one

/-- Base 4-graph `AG(5,2) = SQS(32)` on `32` vertices (`1240` quads, `D = 1`, `alpha0 = 7`). -/
def sqs32Quads_chunk0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7), (0, 1, 8, 9), (0, 1, 10, 11), (0, 1, 12, 13), (0, 1, 14, 15), (0, 1, 16, 17), (0, 1, 18, 19), (0, 1, 20, 21),
  (0, 1, 22, 23), (0, 1, 24, 25), (0, 1, 26, 27), (0, 1, 28, 29), (0, 1, 30, 31), (0, 2, 4, 6), (0, 2, 5, 7), (0, 2, 8, 10), (0, 2, 9, 11), (0, 2, 12, 14),
  (0, 2, 13, 15), (0, 2, 16, 18), (0, 2, 17, 19), (0, 2, 20, 22), (0, 2, 21, 23), (0, 2, 24, 26), (0, 2, 25, 27), (0, 2, 28, 30), (0, 2, 29, 31), (0, 3, 4, 7),
  (0, 3, 5, 6), (0, 3, 8, 11), (0, 3, 9, 10), (0, 3, 12, 15), (0, 3, 13, 14), (0, 3, 16, 19), (0, 3, 17, 18), (0, 3, 20, 23), (0, 3, 21, 22), (0, 3, 24, 27),
  (0, 3, 25, 26), (0, 3, 28, 31), (0, 3, 29, 30), (0, 4, 8, 12), (0, 4, 9, 13), (0, 4, 10, 14), (0, 4, 11, 15), (0, 4, 16, 20), (0, 4, 17, 21), (0, 4, 18, 22),
  (0, 4, 19, 23), (0, 4, 24, 28), (0, 4, 25, 29), (0, 4, 26, 30), (0, 4, 27, 31), (0, 5, 8, 13), (0, 5, 9, 12), (0, 5, 10, 15), (0, 5, 11, 14), (0, 5, 16, 21),
  (0, 5, 17, 20), (0, 5, 18, 23), (0, 5, 19, 22), (0, 5, 24, 29), (0, 5, 25, 28), (0, 5, 26, 31), (0, 5, 27, 30), (0, 6, 8, 14), (0, 6, 9, 15), (0, 6, 10, 12),
  (0, 6, 11, 13), (0, 6, 16, 22), (0, 6, 17, 23), (0, 6, 18, 20), (0, 6, 19, 21), (0, 6, 24, 30), (0, 6, 25, 31), (0, 6, 26, 28), (0, 6, 27, 29), (0, 7, 8, 15),
  (0, 7, 9, 14), (0, 7, 10, 13), (0, 7, 11, 12), (0, 7, 16, 23), (0, 7, 17, 22), (0, 7, 18, 21), (0, 7, 19, 20), (0, 7, 24, 31), (0, 7, 25, 30), (0, 7, 26, 29),
  (0, 7, 27, 28), (0, 8, 16, 24), (0, 8, 17, 25), (0, 8, 18, 26), (0, 8, 19, 27), (0, 8, 20, 28), (0, 8, 21, 29), (0, 8, 22, 30), (0, 8, 23, 31), (0, 9, 16, 25)
]

def sqs32Quads_chunk1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 9, 17, 24), (0, 9, 18, 27), (0, 9, 19, 26), (0, 9, 20, 29), (0, 9, 21, 28), (0, 9, 22, 31), (0, 9, 23, 30), (0, 10, 16, 26), (0, 10, 17, 27), (0, 10, 18, 24),
  (0, 10, 19, 25), (0, 10, 20, 30), (0, 10, 21, 31), (0, 10, 22, 28), (0, 10, 23, 29), (0, 11, 16, 27), (0, 11, 17, 26), (0, 11, 18, 25), (0, 11, 19, 24), (0, 11, 20, 31),
  (0, 11, 21, 30), (0, 11, 22, 29), (0, 11, 23, 28), (0, 12, 16, 28), (0, 12, 17, 29), (0, 12, 18, 30), (0, 12, 19, 31), (0, 12, 20, 24), (0, 12, 21, 25), (0, 12, 22, 26),
  (0, 12, 23, 27), (0, 13, 16, 29), (0, 13, 17, 28), (0, 13, 18, 31), (0, 13, 19, 30), (0, 13, 20, 25), (0, 13, 21, 24), (0, 13, 22, 27), (0, 13, 23, 26), (0, 14, 16, 30),
  (0, 14, 17, 31), (0, 14, 18, 28), (0, 14, 19, 29), (0, 14, 20, 26), (0, 14, 21, 27), (0, 14, 22, 24), (0, 14, 23, 25), (0, 15, 16, 31), (0, 15, 17, 30), (0, 15, 18, 29),
  (0, 15, 19, 28), (0, 15, 20, 27), (0, 15, 21, 26), (0, 15, 22, 25), (0, 15, 23, 24), (1, 2, 4, 7), (1, 2, 5, 6), (1, 2, 8, 11), (1, 2, 9, 10), (1, 2, 12, 15),
  (1, 2, 13, 14), (1, 2, 16, 19), (1, 2, 17, 18), (1, 2, 20, 23), (1, 2, 21, 22), (1, 2, 24, 27), (1, 2, 25, 26), (1, 2, 28, 31), (1, 2, 29, 30), (1, 3, 4, 6),
  (1, 3, 5, 7), (1, 3, 8, 10), (1, 3, 9, 11), (1, 3, 12, 14), (1, 3, 13, 15), (1, 3, 16, 18), (1, 3, 17, 19), (1, 3, 20, 22), (1, 3, 21, 23), (1, 3, 24, 26),
  (1, 3, 25, 27), (1, 3, 28, 30), (1, 3, 29, 31), (1, 4, 8, 13), (1, 4, 9, 12), (1, 4, 10, 15), (1, 4, 11, 14), (1, 4, 16, 21), (1, 4, 17, 20), (1, 4, 18, 23),
  (1, 4, 19, 22), (1, 4, 24, 29), (1, 4, 25, 28), (1, 4, 26, 31), (1, 4, 27, 30), (1, 5, 8, 12), (1, 5, 9, 13), (1, 5, 10, 14), (1, 5, 11, 15), (1, 5, 16, 20)
]

def sqs32Quads_chunk2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1, 5, 17, 21), (1, 5, 18, 22), (1, 5, 19, 23), (1, 5, 24, 28), (1, 5, 25, 29), (1, 5, 26, 30), (1, 5, 27, 31), (1, 6, 8, 15), (1, 6, 9, 14), (1, 6, 10, 13),
  (1, 6, 11, 12), (1, 6, 16, 23), (1, 6, 17, 22), (1, 6, 18, 21), (1, 6, 19, 20), (1, 6, 24, 31), (1, 6, 25, 30), (1, 6, 26, 29), (1, 6, 27, 28), (1, 7, 8, 14),
  (1, 7, 9, 15), (1, 7, 10, 12), (1, 7, 11, 13), (1, 7, 16, 22), (1, 7, 17, 23), (1, 7, 18, 20), (1, 7, 19, 21), (1, 7, 24, 30), (1, 7, 25, 31), (1, 7, 26, 28),
  (1, 7, 27, 29), (1, 8, 16, 25), (1, 8, 17, 24), (1, 8, 18, 27), (1, 8, 19, 26), (1, 8, 20, 29), (1, 8, 21, 28), (1, 8, 22, 31), (1, 8, 23, 30), (1, 9, 16, 24),
  (1, 9, 17, 25), (1, 9, 18, 26), (1, 9, 19, 27), (1, 9, 20, 28), (1, 9, 21, 29), (1, 9, 22, 30), (1, 9, 23, 31), (1, 10, 16, 27), (1, 10, 17, 26), (1, 10, 18, 25),
  (1, 10, 19, 24), (1, 10, 20, 31), (1, 10, 21, 30), (1, 10, 22, 29), (1, 10, 23, 28), (1, 11, 16, 26), (1, 11, 17, 27), (1, 11, 18, 24), (1, 11, 19, 25), (1, 11, 20, 30),
  (1, 11, 21, 31), (1, 11, 22, 28), (1, 11, 23, 29), (1, 12, 16, 29), (1, 12, 17, 28), (1, 12, 18, 31), (1, 12, 19, 30), (1, 12, 20, 25), (1, 12, 21, 24), (1, 12, 22, 27),
  (1, 12, 23, 26), (1, 13, 16, 28), (1, 13, 17, 29), (1, 13, 18, 30), (1, 13, 19, 31), (1, 13, 20, 24), (1, 13, 21, 25), (1, 13, 22, 26), (1, 13, 23, 27), (1, 14, 16, 31),
  (1, 14, 17, 30), (1, 14, 18, 29), (1, 14, 19, 28), (1, 14, 20, 27), (1, 14, 21, 26), (1, 14, 22, 25), (1, 14, 23, 24), (1, 15, 16, 30), (1, 15, 17, 31), (1, 15, 18, 28),
  (1, 15, 19, 29), (1, 15, 20, 26), (1, 15, 21, 27), (1, 15, 22, 24), (1, 15, 23, 25), (2, 3, 4, 5), (2, 3, 6, 7), (2, 3, 8, 9), (2, 3, 10, 11), (2, 3, 12, 13)
]

def sqs32Quads_chunk3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2, 3, 14, 15), (2, 3, 16, 17), (2, 3, 18, 19), (2, 3, 20, 21), (2, 3, 22, 23), (2, 3, 24, 25), (2, 3, 26, 27), (2, 3, 28, 29), (2, 3, 30, 31), (2, 4, 8, 14),
  (2, 4, 9, 15), (2, 4, 10, 12), (2, 4, 11, 13), (2, 4, 16, 22), (2, 4, 17, 23), (2, 4, 18, 20), (2, 4, 19, 21), (2, 4, 24, 30), (2, 4, 25, 31), (2, 4, 26, 28),
  (2, 4, 27, 29), (2, 5, 8, 15), (2, 5, 9, 14), (2, 5, 10, 13), (2, 5, 11, 12), (2, 5, 16, 23), (2, 5, 17, 22), (2, 5, 18, 21), (2, 5, 19, 20), (2, 5, 24, 31),
  (2, 5, 25, 30), (2, 5, 26, 29), (2, 5, 27, 28), (2, 6, 8, 12), (2, 6, 9, 13), (2, 6, 10, 14), (2, 6, 11, 15), (2, 6, 16, 20), (2, 6, 17, 21), (2, 6, 18, 22),
  (2, 6, 19, 23), (2, 6, 24, 28), (2, 6, 25, 29), (2, 6, 26, 30), (2, 6, 27, 31), (2, 7, 8, 13), (2, 7, 9, 12), (2, 7, 10, 15), (2, 7, 11, 14), (2, 7, 16, 21),
  (2, 7, 17, 20), (2, 7, 18, 23), (2, 7, 19, 22), (2, 7, 24, 29), (2, 7, 25, 28), (2, 7, 26, 31), (2, 7, 27, 30), (2, 8, 16, 26), (2, 8, 17, 27), (2, 8, 18, 24),
  (2, 8, 19, 25), (2, 8, 20, 30), (2, 8, 21, 31), (2, 8, 22, 28), (2, 8, 23, 29), (2, 9, 16, 27), (2, 9, 17, 26), (2, 9, 18, 25), (2, 9, 19, 24), (2, 9, 20, 31),
  (2, 9, 21, 30), (2, 9, 22, 29), (2, 9, 23, 28), (2, 10, 16, 24), (2, 10, 17, 25), (2, 10, 18, 26), (2, 10, 19, 27), (2, 10, 20, 28), (2, 10, 21, 29), (2, 10, 22, 30),
  (2, 10, 23, 31), (2, 11, 16, 25), (2, 11, 17, 24), (2, 11, 18, 27), (2, 11, 19, 26), (2, 11, 20, 29), (2, 11, 21, 28), (2, 11, 22, 31), (2, 11, 23, 30), (2, 12, 16, 30),
  (2, 12, 17, 31), (2, 12, 18, 28), (2, 12, 19, 29), (2, 12, 20, 26), (2, 12, 21, 27), (2, 12, 22, 24), (2, 12, 23, 25), (2, 13, 16, 31), (2, 13, 17, 30), (2, 13, 18, 29)
]

def sqs32Quads_chunk4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2, 13, 19, 28), (2, 13, 20, 27), (2, 13, 21, 26), (2, 13, 22, 25), (2, 13, 23, 24), (2, 14, 16, 28), (2, 14, 17, 29), (2, 14, 18, 30), (2, 14, 19, 31), (2, 14, 20, 24),
  (2, 14, 21, 25), (2, 14, 22, 26), (2, 14, 23, 27), (2, 15, 16, 29), (2, 15, 17, 28), (2, 15, 18, 31), (2, 15, 19, 30), (2, 15, 20, 25), (2, 15, 21, 24), (2, 15, 22, 27),
  (2, 15, 23, 26), (3, 4, 8, 15), (3, 4, 9, 14), (3, 4, 10, 13), (3, 4, 11, 12), (3, 4, 16, 23), (3, 4, 17, 22), (3, 4, 18, 21), (3, 4, 19, 20), (3, 4, 24, 31),
  (3, 4, 25, 30), (3, 4, 26, 29), (3, 4, 27, 28), (3, 5, 8, 14), (3, 5, 9, 15), (3, 5, 10, 12), (3, 5, 11, 13), (3, 5, 16, 22), (3, 5, 17, 23), (3, 5, 18, 20),
  (3, 5, 19, 21), (3, 5, 24, 30), (3, 5, 25, 31), (3, 5, 26, 28), (3, 5, 27, 29), (3, 6, 8, 13), (3, 6, 9, 12), (3, 6, 10, 15), (3, 6, 11, 14), (3, 6, 16, 21),
  (3, 6, 17, 20), (3, 6, 18, 23), (3, 6, 19, 22), (3, 6, 24, 29), (3, 6, 25, 28), (3, 6, 26, 31), (3, 6, 27, 30), (3, 7, 8, 12), (3, 7, 9, 13), (3, 7, 10, 14),
  (3, 7, 11, 15), (3, 7, 16, 20), (3, 7, 17, 21), (3, 7, 18, 22), (3, 7, 19, 23), (3, 7, 24, 28), (3, 7, 25, 29), (3, 7, 26, 30), (3, 7, 27, 31), (3, 8, 16, 27),
  (3, 8, 17, 26), (3, 8, 18, 25), (3, 8, 19, 24), (3, 8, 20, 31), (3, 8, 21, 30), (3, 8, 22, 29), (3, 8, 23, 28), (3, 9, 16, 26), (3, 9, 17, 27), (3, 9, 18, 24),
  (3, 9, 19, 25), (3, 9, 20, 30), (3, 9, 21, 31), (3, 9, 22, 28), (3, 9, 23, 29), (3, 10, 16, 25), (3, 10, 17, 24), (3, 10, 18, 27), (3, 10, 19, 26), (3, 10, 20, 29),
  (3, 10, 21, 28), (3, 10, 22, 31), (3, 10, 23, 30), (3, 11, 16, 24), (3, 11, 17, 25), (3, 11, 18, 26), (3, 11, 19, 27), (3, 11, 20, 28), (3, 11, 21, 29), (3, 11, 22, 30)
]

def sqs32Quads_chunk5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 11, 23, 31), (3, 12, 16, 31), (3, 12, 17, 30), (3, 12, 18, 29), (3, 12, 19, 28), (3, 12, 20, 27), (3, 12, 21, 26), (3, 12, 22, 25), (3, 12, 23, 24), (3, 13, 16, 30),
  (3, 13, 17, 31), (3, 13, 18, 28), (3, 13, 19, 29), (3, 13, 20, 26), (3, 13, 21, 27), (3, 13, 22, 24), (3, 13, 23, 25), (3, 14, 16, 29), (3, 14, 17, 28), (3, 14, 18, 31),
  (3, 14, 19, 30), (3, 14, 20, 25), (3, 14, 21, 24), (3, 14, 22, 27), (3, 14, 23, 26), (3, 15, 16, 28), (3, 15, 17, 29), (3, 15, 18, 30), (3, 15, 19, 31), (3, 15, 20, 24),
  (3, 15, 21, 25), (3, 15, 22, 26), (3, 15, 23, 27), (4, 5, 6, 7), (4, 5, 8, 9), (4, 5, 10, 11), (4, 5, 12, 13), (4, 5, 14, 15), (4, 5, 16, 17), (4, 5, 18, 19),
  (4, 5, 20, 21), (4, 5, 22, 23), (4, 5, 24, 25), (4, 5, 26, 27), (4, 5, 28, 29), (4, 5, 30, 31), (4, 6, 8, 10), (4, 6, 9, 11), (4, 6, 12, 14), (4, 6, 13, 15),
  (4, 6, 16, 18), (4, 6, 17, 19), (4, 6, 20, 22), (4, 6, 21, 23), (4, 6, 24, 26), (4, 6, 25, 27), (4, 6, 28, 30), (4, 6, 29, 31), (4, 7, 8, 11), (4, 7, 9, 10),
  (4, 7, 12, 15), (4, 7, 13, 14), (4, 7, 16, 19), (4, 7, 17, 18), (4, 7, 20, 23), (4, 7, 21, 22), (4, 7, 24, 27), (4, 7, 25, 26), (4, 7, 28, 31), (4, 7, 29, 30),
  (4, 8, 16, 28), (4, 8, 17, 29), (4, 8, 18, 30), (4, 8, 19, 31), (4, 8, 20, 24), (4, 8, 21, 25), (4, 8, 22, 26), (4, 8, 23, 27), (4, 9, 16, 29), (4, 9, 17, 28),
  (4, 9, 18, 31), (4, 9, 19, 30), (4, 9, 20, 25), (4, 9, 21, 24), (4, 9, 22, 27), (4, 9, 23, 26), (4, 10, 16, 30), (4, 10, 17, 31), (4, 10, 18, 28), (4, 10, 19, 29),
  (4, 10, 20, 26), (4, 10, 21, 27), (4, 10, 22, 24), (4, 10, 23, 25), (4, 11, 16, 31), (4, 11, 17, 30), (4, 11, 18, 29), (4, 11, 19, 28), (4, 11, 20, 27), (4, 11, 21, 26)
]

def sqs32Quads_chunk6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4, 11, 22, 25), (4, 11, 23, 24), (4, 12, 16, 24), (4, 12, 17, 25), (4, 12, 18, 26), (4, 12, 19, 27), (4, 12, 20, 28), (4, 12, 21, 29), (4, 12, 22, 30), (4, 12, 23, 31),
  (4, 13, 16, 25), (4, 13, 17, 24), (4, 13, 18, 27), (4, 13, 19, 26), (4, 13, 20, 29), (4, 13, 21, 28), (4, 13, 22, 31), (4, 13, 23, 30), (4, 14, 16, 26), (4, 14, 17, 27),
  (4, 14, 18, 24), (4, 14, 19, 25), (4, 14, 20, 30), (4, 14, 21, 31), (4, 14, 22, 28), (4, 14, 23, 29), (4, 15, 16, 27), (4, 15, 17, 26), (4, 15, 18, 25), (4, 15, 19, 24),
  (4, 15, 20, 31), (4, 15, 21, 30), (4, 15, 22, 29), (4, 15, 23, 28), (5, 6, 8, 11), (5, 6, 9, 10), (5, 6, 12, 15), (5, 6, 13, 14), (5, 6, 16, 19), (5, 6, 17, 18),
  (5, 6, 20, 23), (5, 6, 21, 22), (5, 6, 24, 27), (5, 6, 25, 26), (5, 6, 28, 31), (5, 6, 29, 30), (5, 7, 8, 10), (5, 7, 9, 11), (5, 7, 12, 14), (5, 7, 13, 15),
  (5, 7, 16, 18), (5, 7, 17, 19), (5, 7, 20, 22), (5, 7, 21, 23), (5, 7, 24, 26), (5, 7, 25, 27), (5, 7, 28, 30), (5, 7, 29, 31), (5, 8, 16, 29), (5, 8, 17, 28),
  (5, 8, 18, 31), (5, 8, 19, 30), (5, 8, 20, 25), (5, 8, 21, 24), (5, 8, 22, 27), (5, 8, 23, 26), (5, 9, 16, 28), (5, 9, 17, 29), (5, 9, 18, 30), (5, 9, 19, 31),
  (5, 9, 20, 24), (5, 9, 21, 25), (5, 9, 22, 26), (5, 9, 23, 27), (5, 10, 16, 31), (5, 10, 17, 30), (5, 10, 18, 29), (5, 10, 19, 28), (5, 10, 20, 27), (5, 10, 21, 26),
  (5, 10, 22, 25), (5, 10, 23, 24), (5, 11, 16, 30), (5, 11, 17, 31), (5, 11, 18, 28), (5, 11, 19, 29), (5, 11, 20, 26), (5, 11, 21, 27), (5, 11, 22, 24), (5, 11, 23, 25),
  (5, 12, 16, 25), (5, 12, 17, 24), (5, 12, 18, 27), (5, 12, 19, 26), (5, 12, 20, 29), (5, 12, 21, 28), (5, 12, 22, 31), (5, 12, 23, 30), (5, 13, 16, 24), (5, 13, 17, 25)
]

def sqs32Quads_chunk7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (5, 13, 18, 26), (5, 13, 19, 27), (5, 13, 20, 28), (5, 13, 21, 29), (5, 13, 22, 30), (5, 13, 23, 31), (5, 14, 16, 27), (5, 14, 17, 26), (5, 14, 18, 25), (5, 14, 19, 24),
  (5, 14, 20, 31), (5, 14, 21, 30), (5, 14, 22, 29), (5, 14, 23, 28), (5, 15, 16, 26), (5, 15, 17, 27), (5, 15, 18, 24), (5, 15, 19, 25), (5, 15, 20, 30), (5, 15, 21, 31),
  (5, 15, 22, 28), (5, 15, 23, 29), (6, 7, 8, 9), (6, 7, 10, 11), (6, 7, 12, 13), (6, 7, 14, 15), (6, 7, 16, 17), (6, 7, 18, 19), (6, 7, 20, 21), (6, 7, 22, 23),
  (6, 7, 24, 25), (6, 7, 26, 27), (6, 7, 28, 29), (6, 7, 30, 31), (6, 8, 16, 30), (6, 8, 17, 31), (6, 8, 18, 28), (6, 8, 19, 29), (6, 8, 20, 26), (6, 8, 21, 27),
  (6, 8, 22, 24), (6, 8, 23, 25), (6, 9, 16, 31), (6, 9, 17, 30), (6, 9, 18, 29), (6, 9, 19, 28), (6, 9, 20, 27), (6, 9, 21, 26), (6, 9, 22, 25), (6, 9, 23, 24),
  (6, 10, 16, 28), (6, 10, 17, 29), (6, 10, 18, 30), (6, 10, 19, 31), (6, 10, 20, 24), (6, 10, 21, 25), (6, 10, 22, 26), (6, 10, 23, 27), (6, 11, 16, 29), (6, 11, 17, 28),
  (6, 11, 18, 31), (6, 11, 19, 30), (6, 11, 20, 25), (6, 11, 21, 24), (6, 11, 22, 27), (6, 11, 23, 26), (6, 12, 16, 26), (6, 12, 17, 27), (6, 12, 18, 24), (6, 12, 19, 25),
  (6, 12, 20, 30), (6, 12, 21, 31), (6, 12, 22, 28), (6, 12, 23, 29), (6, 13, 16, 27), (6, 13, 17, 26), (6, 13, 18, 25), (6, 13, 19, 24), (6, 13, 20, 31), (6, 13, 21, 30),
  (6, 13, 22, 29), (6, 13, 23, 28), (6, 14, 16, 24), (6, 14, 17, 25), (6, 14, 18, 26), (6, 14, 19, 27), (6, 14, 20, 28), (6, 14, 21, 29), (6, 14, 22, 30), (6, 14, 23, 31),
  (6, 15, 16, 25), (6, 15, 17, 24), (6, 15, 18, 27), (6, 15, 19, 26), (6, 15, 20, 29), (6, 15, 21, 28), (6, 15, 22, 31), (6, 15, 23, 30), (7, 8, 16, 31), (7, 8, 17, 30)
]

def sqs32Quads_chunk8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (7, 8, 18, 29), (7, 8, 19, 28), (7, 8, 20, 27), (7, 8, 21, 26), (7, 8, 22, 25), (7, 8, 23, 24), (7, 9, 16, 30), (7, 9, 17, 31), (7, 9, 18, 28), (7, 9, 19, 29),
  (7, 9, 20, 26), (7, 9, 21, 27), (7, 9, 22, 24), (7, 9, 23, 25), (7, 10, 16, 29), (7, 10, 17, 28), (7, 10, 18, 31), (7, 10, 19, 30), (7, 10, 20, 25), (7, 10, 21, 24),
  (7, 10, 22, 27), (7, 10, 23, 26), (7, 11, 16, 28), (7, 11, 17, 29), (7, 11, 18, 30), (7, 11, 19, 31), (7, 11, 20, 24), (7, 11, 21, 25), (7, 11, 22, 26), (7, 11, 23, 27),
  (7, 12, 16, 27), (7, 12, 17, 26), (7, 12, 18, 25), (7, 12, 19, 24), (7, 12, 20, 31), (7, 12, 21, 30), (7, 12, 22, 29), (7, 12, 23, 28), (7, 13, 16, 26), (7, 13, 17, 27),
  (7, 13, 18, 24), (7, 13, 19, 25), (7, 13, 20, 30), (7, 13, 21, 31), (7, 13, 22, 28), (7, 13, 23, 29), (7, 14, 16, 25), (7, 14, 17, 24), (7, 14, 18, 27), (7, 14, 19, 26),
  (7, 14, 20, 29), (7, 14, 21, 28), (7, 14, 22, 31), (7, 14, 23, 30), (7, 15, 16, 24), (7, 15, 17, 25), (7, 15, 18, 26), (7, 15, 19, 27), (7, 15, 20, 28), (7, 15, 21, 29),
  (7, 15, 22, 30), (7, 15, 23, 31), (8, 9, 10, 11), (8, 9, 12, 13), (8, 9, 14, 15), (8, 9, 16, 17), (8, 9, 18, 19), (8, 9, 20, 21), (8, 9, 22, 23), (8, 9, 24, 25),
  (8, 9, 26, 27), (8, 9, 28, 29), (8, 9, 30, 31), (8, 10, 12, 14), (8, 10, 13, 15), (8, 10, 16, 18), (8, 10, 17, 19), (8, 10, 20, 22), (8, 10, 21, 23), (8, 10, 24, 26),
  (8, 10, 25, 27), (8, 10, 28, 30), (8, 10, 29, 31), (8, 11, 12, 15), (8, 11, 13, 14), (8, 11, 16, 19), (8, 11, 17, 18), (8, 11, 20, 23), (8, 11, 21, 22), (8, 11, 24, 27),
  (8, 11, 25, 26), (8, 11, 28, 31), (8, 11, 29, 30), (8, 12, 16, 20), (8, 12, 17, 21), (8, 12, 18, 22), (8, 12, 19, 23), (8, 12, 24, 28), (8, 12, 25, 29), (8, 12, 26, 30)
]

def sqs32Quads_chunk9 : List (ℕ × ℕ × ℕ × ℕ) := [
  (8, 12, 27, 31), (8, 13, 16, 21), (8, 13, 17, 20), (8, 13, 18, 23), (8, 13, 19, 22), (8, 13, 24, 29), (8, 13, 25, 28), (8, 13, 26, 31), (8, 13, 27, 30), (8, 14, 16, 22),
  (8, 14, 17, 23), (8, 14, 18, 20), (8, 14, 19, 21), (8, 14, 24, 30), (8, 14, 25, 31), (8, 14, 26, 28), (8, 14, 27, 29), (8, 15, 16, 23), (8, 15, 17, 22), (8, 15, 18, 21),
  (8, 15, 19, 20), (8, 15, 24, 31), (8, 15, 25, 30), (8, 15, 26, 29), (8, 15, 27, 28), (9, 10, 12, 15), (9, 10, 13, 14), (9, 10, 16, 19), (9, 10, 17, 18), (9, 10, 20, 23),
  (9, 10, 21, 22), (9, 10, 24, 27), (9, 10, 25, 26), (9, 10, 28, 31), (9, 10, 29, 30), (9, 11, 12, 14), (9, 11, 13, 15), (9, 11, 16, 18), (9, 11, 17, 19), (9, 11, 20, 22),
  (9, 11, 21, 23), (9, 11, 24, 26), (9, 11, 25, 27), (9, 11, 28, 30), (9, 11, 29, 31), (9, 12, 16, 21), (9, 12, 17, 20), (9, 12, 18, 23), (9, 12, 19, 22), (9, 12, 24, 29),
  (9, 12, 25, 28), (9, 12, 26, 31), (9, 12, 27, 30), (9, 13, 16, 20), (9, 13, 17, 21), (9, 13, 18, 22), (9, 13, 19, 23), (9, 13, 24, 28), (9, 13, 25, 29), (9, 13, 26, 30),
  (9, 13, 27, 31), (9, 14, 16, 23), (9, 14, 17, 22), (9, 14, 18, 21), (9, 14, 19, 20), (9, 14, 24, 31), (9, 14, 25, 30), (9, 14, 26, 29), (9, 14, 27, 28), (9, 15, 16, 22),
  (9, 15, 17, 23), (9, 15, 18, 20), (9, 15, 19, 21), (9, 15, 24, 30), (9, 15, 25, 31), (9, 15, 26, 28), (9, 15, 27, 29), (10, 11, 12, 13), (10, 11, 14, 15), (10, 11, 16, 17),
  (10, 11, 18, 19), (10, 11, 20, 21), (10, 11, 22, 23), (10, 11, 24, 25), (10, 11, 26, 27), (10, 11, 28, 29), (10, 11, 30, 31), (10, 12, 16, 22), (10, 12, 17, 23), (10, 12, 18, 20),
  (10, 12, 19, 21), (10, 12, 24, 30), (10, 12, 25, 31), (10, 12, 26, 28), (10, 12, 27, 29), (10, 13, 16, 23), (10, 13, 17, 22), (10, 13, 18, 21), (10, 13, 19, 20), (10, 13, 24, 31)
]

def sqs32Quads_chunk10 : List (ℕ × ℕ × ℕ × ℕ) := [
  (10, 13, 25, 30), (10, 13, 26, 29), (10, 13, 27, 28), (10, 14, 16, 20), (10, 14, 17, 21), (10, 14, 18, 22), (10, 14, 19, 23), (10, 14, 24, 28), (10, 14, 25, 29), (10, 14, 26, 30),
  (10, 14, 27, 31), (10, 15, 16, 21), (10, 15, 17, 20), (10, 15, 18, 23), (10, 15, 19, 22), (10, 15, 24, 29), (10, 15, 25, 28), (10, 15, 26, 31), (10, 15, 27, 30), (11, 12, 16, 23),
  (11, 12, 17, 22), (11, 12, 18, 21), (11, 12, 19, 20), (11, 12, 24, 31), (11, 12, 25, 30), (11, 12, 26, 29), (11, 12, 27, 28), (11, 13, 16, 22), (11, 13, 17, 23), (11, 13, 18, 20),
  (11, 13, 19, 21), (11, 13, 24, 30), (11, 13, 25, 31), (11, 13, 26, 28), (11, 13, 27, 29), (11, 14, 16, 21), (11, 14, 17, 20), (11, 14, 18, 23), (11, 14, 19, 22), (11, 14, 24, 29),
  (11, 14, 25, 28), (11, 14, 26, 31), (11, 14, 27, 30), (11, 15, 16, 20), (11, 15, 17, 21), (11, 15, 18, 22), (11, 15, 19, 23), (11, 15, 24, 28), (11, 15, 25, 29), (11, 15, 26, 30),
  (11, 15, 27, 31), (12, 13, 14, 15), (12, 13, 16, 17), (12, 13, 18, 19), (12, 13, 20, 21), (12, 13, 22, 23), (12, 13, 24, 25), (12, 13, 26, 27), (12, 13, 28, 29), (12, 13, 30, 31),
  (12, 14, 16, 18), (12, 14, 17, 19), (12, 14, 20, 22), (12, 14, 21, 23), (12, 14, 24, 26), (12, 14, 25, 27), (12, 14, 28, 30), (12, 14, 29, 31), (12, 15, 16, 19), (12, 15, 17, 18),
  (12, 15, 20, 23), (12, 15, 21, 22), (12, 15, 24, 27), (12, 15, 25, 26), (12, 15, 28, 31), (12, 15, 29, 30), (13, 14, 16, 19), (13, 14, 17, 18), (13, 14, 20, 23), (13, 14, 21, 22),
  (13, 14, 24, 27), (13, 14, 25, 26), (13, 14, 28, 31), (13, 14, 29, 30), (13, 15, 16, 18), (13, 15, 17, 19), (13, 15, 20, 22), (13, 15, 21, 23), (13, 15, 24, 26), (13, 15, 25, 27),
  (13, 15, 28, 30), (13, 15, 29, 31), (14, 15, 16, 17), (14, 15, 18, 19), (14, 15, 20, 21), (14, 15, 22, 23), (14, 15, 24, 25), (14, 15, 26, 27), (14, 15, 28, 29), (14, 15, 30, 31)
]

def sqs32Quads_chunk11 : List (ℕ × ℕ × ℕ × ℕ) := [
  (16, 17, 18, 19), (16, 17, 20, 21), (16, 17, 22, 23), (16, 17, 24, 25), (16, 17, 26, 27), (16, 17, 28, 29), (16, 17, 30, 31), (16, 18, 20, 22), (16, 18, 21, 23), (16, 18, 24, 26),
  (16, 18, 25, 27), (16, 18, 28, 30), (16, 18, 29, 31), (16, 19, 20, 23), (16, 19, 21, 22), (16, 19, 24, 27), (16, 19, 25, 26), (16, 19, 28, 31), (16, 19, 29, 30), (16, 20, 24, 28),
  (16, 20, 25, 29), (16, 20, 26, 30), (16, 20, 27, 31), (16, 21, 24, 29), (16, 21, 25, 28), (16, 21, 26, 31), (16, 21, 27, 30), (16, 22, 24, 30), (16, 22, 25, 31), (16, 22, 26, 28),
  (16, 22, 27, 29), (16, 23, 24, 31), (16, 23, 25, 30), (16, 23, 26, 29), (16, 23, 27, 28), (17, 18, 20, 23), (17, 18, 21, 22), (17, 18, 24, 27), (17, 18, 25, 26), (17, 18, 28, 31),
  (17, 18, 29, 30), (17, 19, 20, 22), (17, 19, 21, 23), (17, 19, 24, 26), (17, 19, 25, 27), (17, 19, 28, 30), (17, 19, 29, 31), (17, 20, 24, 29), (17, 20, 25, 28), (17, 20, 26, 31),
  (17, 20, 27, 30), (17, 21, 24, 28), (17, 21, 25, 29), (17, 21, 26, 30), (17, 21, 27, 31), (17, 22, 24, 31), (17, 22, 25, 30), (17, 22, 26, 29), (17, 22, 27, 28), (17, 23, 24, 30),
  (17, 23, 25, 31), (17, 23, 26, 28), (17, 23, 27, 29), (18, 19, 20, 21), (18, 19, 22, 23), (18, 19, 24, 25), (18, 19, 26, 27), (18, 19, 28, 29), (18, 19, 30, 31), (18, 20, 24, 30),
  (18, 20, 25, 31), (18, 20, 26, 28), (18, 20, 27, 29), (18, 21, 24, 31), (18, 21, 25, 30), (18, 21, 26, 29), (18, 21, 27, 28), (18, 22, 24, 28), (18, 22, 25, 29), (18, 22, 26, 30),
  (18, 22, 27, 31), (18, 23, 24, 29), (18, 23, 25, 28), (18, 23, 26, 31), (18, 23, 27, 30), (19, 20, 24, 31), (19, 20, 25, 30), (19, 20, 26, 29), (19, 20, 27, 28), (19, 21, 24, 30),
  (19, 21, 25, 31), (19, 21, 26, 28), (19, 21, 27, 29), (19, 22, 24, 29), (19, 22, 25, 28), (19, 22, 26, 31), (19, 22, 27, 30), (19, 23, 24, 28), (19, 23, 25, 29), (19, 23, 26, 30)
]

def sqs32Quads_chunk12 : List (ℕ × ℕ × ℕ × ℕ) := [
  (19, 23, 27, 31), (20, 21, 22, 23), (20, 21, 24, 25), (20, 21, 26, 27), (20, 21, 28, 29), (20, 21, 30, 31), (20, 22, 24, 26), (20, 22, 25, 27), (20, 22, 28, 30), (20, 22, 29, 31),
  (20, 23, 24, 27), (20, 23, 25, 26), (20, 23, 28, 31), (20, 23, 29, 30), (21, 22, 24, 27), (21, 22, 25, 26), (21, 22, 28, 31), (21, 22, 29, 30), (21, 23, 24, 26), (21, 23, 25, 27),
  (21, 23, 28, 30), (21, 23, 29, 31), (22, 23, 24, 25), (22, 23, 26, 27), (22, 23, 28, 29), (22, 23, 30, 31), (24, 25, 26, 27), (24, 25, 28, 29), (24, 25, 30, 31), (24, 26, 28, 30),
  (24, 26, 29, 31), (24, 27, 28, 31), (24, 27, 29, 30), (25, 26, 28, 31), (25, 26, 29, 30), (25, 27, 28, 30), (25, 27, 29, 31), (26, 27, 28, 29), (26, 27, 30, 31), (28, 29, 30, 31)
]

def sqs32Quads : List (ℕ × ℕ × ℕ × ℕ) :=
  List.flatten [sqs32Quads_chunk0, sqs32Quads_chunk1, sqs32Quads_chunk2, sqs32Quads_chunk3, sqs32Quads_chunk4, sqs32Quads_chunk5, sqs32Quads_chunk6, sqs32Quads_chunk7, sqs32Quads_chunk8, sqs32Quads_chunk9, sqs32Quads_chunk10, sqs32Quads_chunk11, sqs32Quads_chunk12]

theorem sqs32_card : sqs32Quads.length = 1240 := by decide +kernel
theorem sqs32_valid : validQuads 32 sqs32Quads = true := by decide +kernel
theorem sqs32_sorted_bool : isStrictlySortedQuads sqs32Quads = true := by decide +kernel
theorem sqs32_xorZero_bool : allQuadsXorZero sqs32Quads = true := by decide +kernel
theorem sqs32_tripleCodeg_le_one : ∀ x y z : ℕ, tripleCodeg sqs32Quads x y z ≤ 1 :=
  tripleCodeg_le_one_of_xorZero 32 sqs32Quads sqs32_valid sqs32_sorted_bool sqs32_xorZero_bool
theorem sqs32_exists_tripleCodeg_one : ∃ x y z : ℕ, tripleCodeg sqs32Quads x y z = 1 :=
  exists_tripleCodeg_one_of_mem (a := 0) (b := 1) (c := 2) (d := 3) (by decide) sqs32_tripleCodeg_le_one

end Base4Graphs

section WitnessesR4Q5toQ9

/-- Exact 15-type Rule-B dual certificate `y15` for `r = 4, q = 5` (AG(3,2) = SQS(8) + E2, lower bound `9/10`). -/
def y15_r4_q5 : Fin 15 → ℤ := ![-12, 3, -2, 0, 0, 8, -7, 18, -2, 3, 0, -12, 33, 3, -12]

theorem r4_q5_profiles_nonneg_bool :
    allProfilesR4Nonneg 5 8 2 4 y15_r4_q5 = true := by decide

theorem r4_q5_profileDot_nonneg (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile 5 8 2 4 k_in mode) :
    0 ≤ profileDotR4 5 k_in mode y15_r4_q5 :=
  profileDotR4_nonneg_of_allProfilesR4Nonneg r4_q5_profiles_nonneg_bool k_in mode hvalid

theorem r4_q5_polyA_eq : r4PolyA 8 2 14 y15_r4_q5 = -2208 := by decide
theorem r4_q5_polyB_eq : r4PolyB 8 2 14 y15_r4_q5 = -6240 := by decide
theorem r4_q5_polyC_eq : r4PolyC 8 2 14 y15_r4_q5 = -960 := by decide

theorem r4_q5_target_neg_all_s :
    ∀ s : ℕ, 3 ≤ s →
      (s : ℤ) ^ 2 * (r4PolyA 8 2 14 y15_r4_q5 * (s : ℤ) ^ 2 +
        r4PolyB 8 2 14 y15_r4_q5 * (s : ℤ) +
        r4PolyC 8 2 14 y15_r4_q5) < 0 := by
  rw [r4_q5_polyA_eq, r4_q5_polyB_eq, r4_q5_polyC_eq]
  exact ordered_target_r4_neg_for_all_s_ge_three (-2208) (-6240) (-960) (by omega) (by omega) (by omega)

theorem r4_q5_density : ((10 - 1 : ℚ) / 10) = 9 / 10 := by norm_num

/-- Exact 15-type Rule-B dual certificate `y15` for `r = 4, q = 6` (SA_MaxPack(12)_a5 + E2, lower bound `13/14`). -/
def y15_r4_q6 : Fin 15 → ℤ := ![-2, 1, -1, 0, 0, 3, -4, 14, -1, 2, 0, -7, 26, 2, -10]

theorem r4_q6_profiles_nonneg_bool :
    allProfilesR4Nonneg 6 12 2 5 y15_r4_q6 = true := by decide

theorem r4_q6_profileDot_nonneg (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile 6 12 2 5 k_in mode) :
    0 ≤ profileDotR4 6 k_in mode y15_r4_q6 :=
  profileDotR4_nonneg_of_allProfilesR4Nonneg r4_q6_profiles_nonneg_bool k_in mode hvalid

theorem r4_q6_polyA_eq : r4PolyA 12 2 51 y15_r4_q6 = -1328 := by decide
theorem r4_q6_polyB_eq : r4PolyB 12 2 51 y15_r4_q6 = -8832 := by decide
theorem r4_q6_polyC_eq : r4PolyC 12 2 51 y15_r4_q6 = -2176 := by decide

theorem r4_q6_target_neg_all_s :
    ∀ s : ℕ, 3 ≤ s →
      (s : ℤ) ^ 2 * (r4PolyA 12 2 51 y15_r4_q6 * (s : ℤ) ^ 2 +
        r4PolyB 12 2 51 y15_r4_q6 * (s : ℤ) +
        r4PolyC 12 2 51 y15_r4_q6) < 0 := by
  rw [r4_q6_polyA_eq, r4_q6_polyB_eq, r4_q6_polyC_eq]
  exact ordered_target_r4_neg_for_all_s_ge_three (-1328) (-8832) (-2176) (by omega) (by omega) (by omega)

theorem r4_q6_density : ((14 - 1 : ℚ) / 14) = 13 / 14 := by norm_num

/-- Exact 15-type Rule-B dual certificate `y15` for `r = 4, q = 7` (PSL(2,19) SQS(20)_a6 + E4, lower bound `23/24`). -/
def y15_r4_q7 : Fin 15 → ℤ := ![-60, 45, -30, 20, 138, 150, -270, 940, -60, 66, -36, -480, 2250, 150, -340]

theorem r4_q7_profiles_nonneg_bool :
    allProfilesR4Nonneg 7 20 4 6 y15_r4_q7 = true := by decide

theorem r4_q7_profileDot_nonneg (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile 7 20 4 6 k_in mode) :
    0 ≤ profileDotR4 7 k_in mode y15_r4_q7 :=
  profileDotR4_nonneg_of_allProfilesR4Nonneg r4_q7_profiles_nonneg_bool k_in mode hvalid

theorem r4_q7_polyA_eq : r4PolyA 20 4 285 y15_r4_q7 = -176112 := by decide
theorem r4_q7_polyB_eq : r4PolyB 20 4 285 y15_r4_q7 = -2288736 := by decide
theorem r4_q7_polyC_eq : r4PolyC 20 4 285 y15_r4_q7 = 44160 := by decide

theorem r4_q7_target_neg_all_s :
    ∀ s : ℕ, 3 ≤ s →
      (s : ℤ) ^ 2 * (r4PolyA 20 4 285 y15_r4_q7 * (s : ℤ) ^ 2 +
        r4PolyB 20 4 285 y15_r4_q7 * (s : ℤ) +
        r4PolyC 20 4 285 y15_r4_q7) < 0 := by
  rw [r4_q7_polyA_eq, r4_q7_polyB_eq, r4_q7_polyC_eq]
  exact ordered_target_r4_neg_for_all_s_ge_three (-176112) (-2288736) (44160) (by omega) (by omega) (by omega)

theorem r4_q7_density : ((24 - 1 : ℚ) / 24) = 23 / 24 := by norm_num

/-- Exact 15-type Rule-B dual certificate `y15` for `r = 4, q = 8` (AG(5,2) = SQS(32)_a7 + E6, lower bound `37/38`). -/
def y15_r4_q8 : Fin 15 → ℤ := ![-279, 279, -283, 303, 1155, 1023, -2325, 10007, -465, 667, -665, -758, 10007, 1395, -4095]

theorem r4_q8_profiles_nonneg_bool :
    allProfilesR4Nonneg 8 32 6 7 y15_r4_q8 = true := by decide

theorem r4_q8_profileDot_nonneg (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile 8 32 6 7 k_in mode) :
    0 ≤ profileDotR4 8 k_in mode y15_r4_q8 :=
  profileDotR4_nonneg_of_allProfilesR4Nonneg r4_q8_profiles_nonneg_bool k_in mode hvalid

theorem r4_q8_polyA_eq : r4PolyA 32 6 1240 y15_r4_q8 = -8571808 := by decide
theorem r4_q8_polyB_eq : r4PolyB 32 6 1240 y15_r4_q8 = -80618136 := by decide
theorem r4_q8_polyC_eq : r4PolyC 32 6 1240 y15_r4_q8 = 10515184 := by decide

theorem r4_q8_target_neg_all_s :
    ∀ s : ℕ, 3 ≤ s →
      (s : ℤ) ^ 2 * (r4PolyA 32 6 1240 y15_r4_q8 * (s : ℤ) ^ 2 +
        r4PolyB 32 6 1240 y15_r4_q8 * (s : ℤ) +
        r4PolyC 32 6 1240 y15_r4_q8) < 0 := by
  rw [r4_q8_polyA_eq, r4_q8_polyB_eq, r4_q8_polyC_eq]
  exact ordered_target_r4_neg_for_all_s_ge_three (-8571808) (-80618136) (10515184) (by omega) (by omega) (by omega)

theorem r4_q8_density : ((38 - 1 : ℚ) / 38) = 37 / 38 := by norm_num

/-- Exact 15-type Rule-B dual certificate `y15` for `r = 4, q = 9` (AG(5,2) = SQS(32)_a7 + E14, lower bound `45/46`). -/
def y15_r4_q9 : Fin 15 → ℤ := ![-20, 13, -10, 9, 0, 52, -55, 90, -10, 9, 0, -70, 131, 9, 0]

theorem r4_q9_profiles_nonneg_bool :
    allProfilesR4Nonneg 9 32 14 7 y15_r4_q9 = true := by decide

theorem r4_q9_profileDot_nonneg (k_in : ℕ) (mode : RuleBRepMode)
    (hvalid : IsValidRuleBProfile 9 32 14 7 k_in mode) :
    0 ≤ profileDotR4 9 k_in mode y15_r4_q9 :=
  profileDotR4_nonneg_of_allProfilesR4Nonneg r4_q9_profiles_nonneg_bool k_in mode hvalid

theorem r4_q9_polyA_eq : r4PolyA 32 14 1240 y15_r4_q9 = -284160 := by decide
theorem r4_q9_polyB_eq : r4PolyB 32 14 1240 y15_r4_q9 = -2979072 := by decide
theorem r4_q9_polyC_eq : r4PolyC 32 14 1240 y15_r4_q9 = -53760 := by decide

theorem r4_q9_target_neg_all_s :
    ∀ s : ℕ, 3 ≤ s →
      (s : ℤ) ^ 2 * (r4PolyA 32 14 1240 y15_r4_q9 * (s : ℤ) ^ 2 +
        r4PolyB 32 14 1240 y15_r4_q9 * (s : ℤ) +
        r4PolyC 32 14 1240 y15_r4_q9) < 0 := by
  rw [r4_q9_polyA_eq, r4_q9_polyB_eq, r4_q9_polyC_eq]
  exact ordered_target_r4_neg_for_all_s_ge_three (-284160) (-2979072) (-53760) (by omega) (by omega) (by omega)

theorem r4_q9_density : ((46 - 1 : ℚ) / 46) = 45 / 46 := by norm_num

end WitnessesR4Q5toQ9

end FractionalCliqueThreshold
