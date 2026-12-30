module

public import FractionalCliqueThreshold.FarkasDuality
public import Mathlib.Tactic

/-!
# Kernel-Verified Exact Blow-Up Dual Certificates for $q = 4, \dots, 12$ ($r = 3$)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module certifies in the Lean 4 kernel (using pure `decide` / algebraic tactics with zero
`sorry` and zero `native_decide`):
1. For $q = 4$ (`m = 8, D = 2`, lower bound `3/4`): exact maximum pair codegree `D = 2`,
   exact nonnegativity `c · y ≥ 0` across every allowed 4-clique multiset, exact ordered target
   `slope_ord = -45978, intercept_ord = -86052`, and strict negativity for every part size `s ≥ 2`.
2. For all four base 3-graphs (`PG(2,3)`, `AG(2,3)`, `STS(15)_a6`, `STS(21)_a8`): exact edge count
   and exact maximum pair codegree `D`.
3. For all eight Disjoint-Union Extra-Vertex Blow-Up Amplification witnesses ($q = 5, \dots, 12$,
   lower bounds `6/7, 10/11, 12/13, 15/16, 17/18, 19/20, 22/23, 24/25`):
   - Exact nonnegativity `profileDot q k_in r2_in r2_ext y8 ≥ 0` over all valid 8-class profiles,
   - Exact match of `eightClassSlopeOrd` and `eightClassInterceptOrd`,
   - Strict negativity `s^2 * (s * slope_ord + intercept_ord) < 0` for all `s ≥ 2`,
   - Exact rational density `(m - D) / m`.
-/

@[expose] public section

namespace FractionalCliqueThreshold

section ProfileChecker

/-- Decidable check that every valid 8-class profile `(k_in, r2_in, r2_ext)` for parameters
`(q, m0, t, alpha0)` has nonnegative inner product with `y8`. -/
def allProfilesNonneg (q m0 t alpha0 : ℕ) (y8 : Fin 8 → ℤ) : Bool :=
  (List.range (q + 1)).all fun k_in =>
    let k_ext := q - k_in
    (List.range (k_in / 2 + 1)).all fun r2_in =>
      if k_in - r2_in > min m0 alpha0 then true
      else
        (List.range (k_ext / 2 + 1)).all fun r2_ext =>
          if k_ext - r2_ext > t then true
          else decide (0 ≤ profileDot q k_in r2_in r2_ext y8)

/-- Soundness of `allProfilesNonneg`: if it returns `true`, then every valid profile satisfies
`0 ≤ profileDot q k_in r2_in r2_ext y8`. -/
theorem profileDot_nonneg_of_allProfilesNonneg {q m0 t alpha0 : ℕ} {y8 : Fin 8 → ℤ}
    (h : allProfilesNonneg q m0 t alpha0 y8 = true)
    (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ q) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ q - k_in)
    (hin : k_in - r2_in ≤ min m0 alpha0) (hext : (q - k_in) - r2_ext ≤ t) :
    0 ≤ profileDot q k_in r2_in r2_ext y8 := by
  unfold allProfilesNonneg at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h_step := h k_in (by omega) r2_in (by omega)
  have h_not_in : ¬ (k_in - r2_in > min m0 alpha0) := by omega
  simp only [h_not_in, ite_false, List.all_eq_true, List.mem_range] at h_step
  have h_step2 := h_step r2_ext (by omega)
  have h_not_ext : ¬ ((q - k_in) - r2_ext > t) := by omega
  simp only [h_not_ext, ite_false, decide_eq_true_eq] at h_step2
  exact h_step2

/-- Pair codegree of a sorted pair `(a, b)` in a triple list. -/
def pairCodeg (triples : List (ℕ × ℕ × ℕ)) (a b : ℕ) : ℕ :=
  triples.countP fun t =>
    (t.1 == a && t.2.1 == b) || (t.1 == a && t.2.2 == b) || (t.2.1 == a && t.2.2 == b)

/-- Decidable check that every unordered pair `(a < b)` in `0..m0-1` has codegree at most `D`. -/
def allPairCodegLe (m0 D : ℕ) (triples : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range m0).all fun a =>
    (List.range m0).all fun b =>
      if a < b then decide (pairCodeg triples a b ≤ D) else true

/-- Decidable check that some unordered pair `(a < b)` achieves codegree `D`. -/
def existsPairCodegEq (m0 D : ℕ) (triples : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range m0).any fun a =>
    (List.range m0).any fun b =>
      a < b && decide (pairCodeg triples a b == D)

end ProfileChecker

section BaseGraphs

/-- Base 3-graph `PG(2,3)` on `13` vertices (`52` triples, `D = 2`, `alpha <= 4`). -/
def pg23Triples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 3), (0, 1, 9), (0, 2, 8), (0, 2, 12), (0, 3, 9), (0, 4, 5), (0, 4, 7), (0, 5, 7), (0, 6, 10), (0, 6, 11), (0, 8, 12), (0, 10, 11), (1, 2, 4), (1, 2, 10), (1, 3, 9), (1, 4, 10), (1, 5, 6), (1, 5, 8), (1, 6, 8), (1, 7, 11), (1, 7, 12), (1, 11, 12), (2, 3, 5), (2, 3, 11), (2, 4, 10), (2, 5, 11), (2, 6, 7), (2, 6, 9), (2, 7, 9), (2, 8, 12), (3, 4, 6), (3, 4, 12), (3, 5, 11), (3, 6, 12), (3, 7, 8), (3, 7, 10), (3, 8, 10), (4, 5, 7), (4, 6, 12), (4, 8, 9), (4, 8, 11), (4, 9, 11), (5, 6, 8), (5, 9, 10), (5, 9, 12), (5, 10, 12), (6, 7, 9), (6, 10, 11), (7, 8, 10), (7, 11, 12), (8, 9, 11), (9, 10, 12)]

theorem pg23_card : pg23Triples.length = 52 := by decide
theorem pg23_maxCodeg : allPairCodegLe 13 2 pg23Triples = true ∧ existsPairCodegEq 13 2 pg23Triples = true := by
  constructor <;> decide +kernel

/-- Base 3-graph `AG(2,3)` on `9` vertices (`12` triples, `D = 1`, `alpha <= 4`). -/
def ag23Triples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 3, 6), (0, 4, 8), (0, 5, 7), (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 3, 7), (2, 4, 6), (2, 5, 8), (3, 4, 5), (6, 7, 8)]

theorem ag23_card : ag23Triples.length = 12 := by decide
theorem ag23_maxCodeg : allPairCodegLe 9 1 ag23Triples = true ∧ existsPairCodegEq 9 1 ag23Triples = true := by
  constructor <;> decide +kernel

/-- Base 3-graph `STS(15)_a6` on `15` vertices (`35` triples, `D = 1`, `alpha <= 6`). -/
def sts15a6Triples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 4), (0, 2, 8), (0, 3, 9), (0, 5, 7), (0, 6, 11), (0, 10, 13), (0, 12, 14), (1, 2, 11), (1, 3, 8), (1, 5, 14), (1, 6, 13), (1, 7, 12), (1, 9, 10), (2, 3, 6), (2, 4, 9), (2, 5, 12), (2, 7, 10), (2, 13, 14), (3, 4, 12), (3, 5, 10), (3, 7, 13), (3, 11, 14), (4, 5, 13), (4, 6, 7), (4, 8, 14), (4, 10, 11), (5, 6, 8), (5, 9, 11), (6, 9, 12), (6, 10, 14), (7, 8, 11), (7, 9, 14), (8, 9, 13), (8, 10, 12), (11, 12, 13)]

theorem sts15a6_card : sts15a6Triples.length = 35 := by decide
theorem sts15a6_maxCodeg : allPairCodegLe 15 1 sts15a6Triples = true ∧ existsPairCodegEq 15 1 sts15a6Triples = true := by
  constructor <;> decide +kernel

/-- Base 3-graph `STS(21)_a8` on `21` vertices (`70` triples, `D = 1`, `alpha <= 8`). -/
def sts21a8Triples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 9), (0, 2, 4), (0, 3, 18), (0, 5, 13), (0, 6, 7), (0, 8, 10), (0, 11, 16), (0, 12, 14), (0, 15, 20), (0, 17, 19), (1, 2, 13), (1, 3, 17), (1, 4, 7), (1, 5, 20), (1, 6, 12), (1, 8, 14), (1, 10, 11), (1, 15, 18), (1, 16, 19), (2, 3, 6), (2, 5, 9), (2, 7, 19), (2, 8, 15), (2, 10, 20), (2, 11, 12), (2, 14, 18), (2, 16, 17), (3, 4, 19), (3, 5, 12), (3, 7, 11), (3, 8, 16), (3, 9, 20), (3, 10, 14), (3, 13, 15), (4, 5, 17), (4, 6, 15), (4, 8, 18), (4, 9, 14), (4, 10, 16), (4, 11, 13), (4, 12, 20), (5, 6, 8), (5, 7, 14), (5, 10, 18), (5, 11, 19), (5, 15, 16), (6, 9, 16), (6, 10, 13), (6, 11, 18), (6, 14, 17), (6, 19, 20), (7, 8, 12), (7, 9, 13), (7, 10, 15), (7, 16, 20), (7, 17, 18), (8, 9, 11), (8, 13, 19), (8, 17, 20), (9, 10, 17), (9, 12, 15), (9, 18, 19), (10, 12, 19), (11, 14, 20), (11, 15, 17), (12, 13, 17), (12, 16, 18), (13, 14, 16), (13, 18, 20), (14, 15, 19)]

theorem sts21a8_card : sts21a8Triples.length = 70 := by decide
theorem sts21a8_maxCodeg : allPairCodegLe 21 1 sts21a8Triples = true ∧ existsPairCodegEq 21 1 sts21a8Triples = true := by
  constructor <;> decide +kernel

end BaseGraphs

section WitnessQ4

/-- Missing triples of the `q = 4` witness (`m = 8, D = 2`, 29 forbidden multiset triples). -/
def q4Missing : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 7), (0, 1, 4), (0, 2, 4), (0, 2, 5), (0, 3, 6), (0, 6, 7), (1, 1, 1), (1, 1, 2), (1, 2, 3), (1, 3, 5), (1, 4, 6), (1, 5, 6), (2, 2, 2), (2, 2, 7), (2, 3, 3), (2, 4, 4), (2, 5, 5), (2, 6, 6), (2, 6, 7), (3, 3, 3), (3, 4, 5), (3, 4, 6), (4, 4, 4), (4, 5, 7), (5, 5, 5), (5, 7, 7), (6, 6, 6), (7, 7, 7)]

def q4IsForb (a b c : ℕ) : Bool :=
  let x := min a (min b c)
  let z := max a (max b c)
  let y := a + b + c - x - z
  q4Missing.contains (x, y, z)

def q4Dual (a b c : ℕ) : ℤ :=
  match a, b, c with
  | 0, 0, 1 => 1
  | 0, 0, 2 => 6365
  | 0, 0, 3 => 1
  | 0, 0, 4 => 1
  | 0, 0, 5 => 1
  | 0, 0, 6 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => 3637
  | 0, 1, 3 => 1
  | 0, 1, 5 => 1
  | 0, 1, 6 => 1
  | 0, 1, 7 => 1
  | 0, 2, 2 => -6363
  | 0, 2, 3 => -3179
  | 0, 2, 6 => -455
  | 0, 2, 7 => -4319
  | 0, 3, 3 => 1
  | 0, 3, 4 => 1
  | 0, 3, 5 => 1
  | 0, 3, 7 => 1
  | 0, 4, 4 => 1
  | 0, 4, 5 => 1
  | 0, 4, 6 => 1
  | 0, 4, 7 => 1
  | 0, 5, 5 => 1
  | 0, 5, 6 => 1
  | 0, 5, 7 => 1
  | 0, 6, 6 => 1
  | 0, 7, 7 => 13637
  | 1, 1, 3 => 1
  | 1, 1, 4 => 1
  | 1, 1, 5 => 1
  | 1, 1, 6 => 1
  | 1, 1, 7 => 1
  | 1, 2, 2 => -907
  | 1, 2, 4 => -4999
  | 1, 2, 5 => 5457
  | 1, 2, 6 => -3179
  | 1, 2, 7 => 2501
  | 1, 3, 3 => 1
  | 1, 3, 4 => 1
  | 1, 3, 6 => 1
  | 1, 3, 7 => 1
  | 1, 4, 4 => 1
  | 1, 4, 5 => 1
  | 1, 4, 7 => 1
  | 1, 5, 5 => 1
  | 1, 5, 7 => 1
  | 1, 6, 6 => 1
  | 1, 6, 7 => 1
  | 1, 7, 7 => 1
  | 2, 2, 3 => 12729
  | 2, 2, 4 => 10909
  | 2, 2, 5 => -9999
  | 2, 2, 6 => 7273
  | 2, 3, 4 => -9999
  | 2, 3, 5 => 457
  | 2, 3, 6 => -9999
  | 2, 3, 7 => 7501
  | 2, 4, 5 => -455
  | 2, 4, 6 => -9091
  | 2, 4, 7 => 2501
  | 2, 5, 6 => 9545
  | 2, 5, 7 => -7955
  | 2, 7, 7 => -4999
  | 3, 3, 4 => 1
  | 3, 3, 5 => 1
  | 3, 3, 6 => 1
  | 3, 3, 7 => 1
  | 3, 4, 4 => 1
  | 3, 4, 7 => 1
  | 3, 5, 5 => 1
  | 3, 5, 6 => 1
  | 3, 5, 7 => 1
  | 3, 6, 6 => 1
  | 3, 6, 7 => 1
  | 3, 7, 7 => 1
  | 4, 4, 5 => 1
  | 4, 4, 6 => 1
  | 4, 4, 7 => 1
  | 4, 5, 5 => 1
  | 4, 5, 6 => 1
  | 4, 6, 6 => 1
  | 4, 6, 7 => 1
  | 4, 7, 7 => 1
  | 5, 5, 6 => 1
  | 5, 5, 7 => 1
  | 5, 6, 6 => 1
  | 5, 6, 7 => 1
  | 6, 6, 7 => 1
  | 6, 7, 7 => 1
  | _, _, _ => 0

def q4MaxCodeg : ℕ :=
  (List.range 8).foldl (fun acc a =>
    (List.range 8).foldl (fun acc2 b =>
      if a ≤ b then
        let cnt := (List.range 8).countP fun c => q4IsForb a b c
        max acc2 cnt
      else acc2) acc) 0

def q4SlopeOrd : ℤ :=
  (List.range 8).foldl (fun acc a =>
    (List.range 8).foldl (fun acc2 b =>
      (List.range 8).foldl (fun acc3 c =>
        if a ≤ b && b ≤ c && !q4IsForb a b c then
          let mult : ℤ := if a < b && b < c then 6 else 3
          acc3 + mult * q4Dual a b c
        else acc3) acc2) acc) 0

def q4InterceptOrd : ℤ :=
  -((List.range 8).foldl (fun acc a =>
    (List.range 8).foldl (fun acc2 b =>
      (List.range 8).foldl (fun acc3 c =>
        if a ≤ b && b ≤ c && !q4IsForb a b c && (a == b || b == c) then
          acc3 + 3 * q4Dual a b c
        else acc3) acc2) acc) 0)

def q4AllCliquesNonneg : Bool :=
  (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      if b < a then true else
      (List.range 8).all fun c =>
        if c < b then true else
        (List.range 8).all fun d =>
          if d < c then true else
          if (a == b && b == c) || (b == c && c == d) then true else
          if q4IsForb a b c || q4IsForb a b d || q4IsForb a c d || q4IsForb b c d then true
          else decide (0 ≤ q4Dual a b c + q4Dual a b d + q4Dual a c d + q4Dual b c d)

theorem q4_maxCodeg_eq : q4MaxCodeg = 2 := by decide +kernel
theorem q4_slope_eq : q4SlopeOrd = -45978 := by decide +kernel
theorem q4_intercept_eq : q4InterceptOrd = -86052 := by decide +kernel
theorem q4_allCliques_nonneg : q4AllCliquesNonneg = true := by decide +kernel

theorem q4_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * q4SlopeOrd + q4InterceptOrd) < 0 := by
  rw [q4_slope_eq, q4_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-45978) (-86052) (by omega) (by omega)

theorem q4_density : ((8 - 2 : ℚ) / 8) = 3 / 4 := by norm_num

end WitnessQ4

section WitnessesQ5toQ12

/-- Exact 8-class dual certificate `y8` for `q = 5` (PG(2,3) + E1, lower bound `6/7`). -/
def y8_q5 : Fin 8 → ℤ := ![-3, 7, 2, -18, 0, 7, 0, 0]

theorem q5_profiles_nonneg_bool : allProfilesNonneg 5 13 1 4 y8_q5 = true := by decide

theorem q5_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 5) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 5 - k_in)
    (hin : k_in - r2_in ≤ min 13 4) (hext : (5 - k_in) - r2_ext ≤ 1) :
    0 ≤ profileDot 5 k_in r2_in r2_ext y8_q5 :=
  profileDot_nonneg_of_allProfilesNonneg q5_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q5_slope_eq : eightClassSlopeOrd 13 1 52 y8_q5 = -429 := by decide
theorem q5_intercept_eq : eightClassInterceptOrd 13 1 y8_q5 = -2847 := by decide

theorem q5_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 13 1 52 y8_q5 +
      eightClassInterceptOrd 13 1 y8_q5) < 0 := by
  rw [q5_slope_eq, q5_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-429) (-2847) (by omega) (by omega)

theorem q5_density : ((14 - 2 : ℚ) / 14) = 6 / 7 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 6` (AG(2,3) + E2, lower bound `10/11`). -/
def y8_q6 : Fin 8 → ℤ := ![-2, 3, 1, -4, -1, -1, 0, 12]

theorem q6_profiles_nonneg_bool : allProfilesNonneg 6 9 2 4 y8_q6 = true := by decide

theorem q6_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 6) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 6 - k_in)
    (hin : k_in - r2_in ≤ min 9 4) (hext : (6 - k_in) - r2_ext ≤ 2) :
    0 ≤ profileDot 6 k_in r2_in r2_ext y8_q6 :=
  profileDot_nonneg_of_allProfilesNonneg q6_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q6_slope_eq : eightClassSlopeOrd 9 2 12 y8_q6 = -36 := by decide
theorem q6_intercept_eq : eightClassInterceptOrd 9 2 y8_q6 = -450 := by decide

theorem q6_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 9 2 12 y8_q6 +
      eightClassInterceptOrd 9 2 y8_q6) < 0 := by
  rw [q6_slope_eq, q6_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-36) (-450) (by omega) (by omega)

theorem q6_density : ((11 - 1 : ℚ) / 11) = 10 / 11 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 7` (AG(2,3) + E4, lower bound `12/13`). -/
def y8_q7 : Fin 8 → ℤ := ![-90, 120, 29, -76, -20, -20, 78, 78]

theorem q7_profiles_nonneg_bool : allProfilesNonneg 7 9 4 4 y8_q7 = true := by decide

theorem q7_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 7) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 7 - k_in)
    (hin : k_in - r2_in ≤ min 9 4) (hext : (7 - k_in) - r2_ext ≤ 4) :
    0 ≤ profileDot 7 k_in r2_in r2_ext y8_q7 :=
  profileDot_nonneg_of_allProfilesNonneg q7_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q7_slope_eq : eightClassSlopeOrd 9 4 12 y8_q7 = -72 := by decide
theorem q7_intercept_eq : eightClassInterceptOrd 9 4 y8_q7 = -18360 := by decide

theorem q7_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 9 4 12 y8_q7 +
      eightClassInterceptOrd 9 4 y8_q7) < 0 := by
  rw [q7_slope_eq, q7_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-72) (-18360) (by omega) (by omega)

theorem q7_density : ((13 - 1 : ℚ) / 13) = 12 / 13 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 8` (STS(15)_a6 + E1, lower bound `15/16`). -/
def y8_q8 : Fin 8 → ℤ := ![-3, 11, 3, -25, 0, -5, 0, 0]

theorem q8_profiles_nonneg_bool : allProfilesNonneg 8 15 1 6 y8_q8 = true := by decide

theorem q8_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 8) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 8 - k_in)
    (hin : k_in - r2_in ≤ min 15 6) (hext : (8 - k_in) - r2_ext ≤ 1) :
    0 ≤ profileDot 8 k_in r2_in r2_ext y8_q8 :=
  profileDot_nonneg_of_allProfilesNonneg q8_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q8_slope_eq : eightClassSlopeOrd 15 1 35 y8_q8 = -90 := by decide
theorem q8_intercept_eq : eightClassInterceptOrd 15 1 y8_q8 = -5580 := by decide

theorem q8_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 15 1 35 y8_q8 +
      eightClassInterceptOrd 15 1 y8_q8) < 0 := by
  rw [q8_slope_eq, q8_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-90) (-5580) (by omega) (by omega)

theorem q8_density : ((16 - 1 : ℚ) / 16) = 15 / 16 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 9` (STS(15)_a6 + E3, lower bound `17/18`). -/
def y8_q9 : Fin 8 → ℤ := ![-10, 30, 7, -51, -4, -4, 41, 41]

theorem q9_profiles_nonneg_bool : allProfilesNonneg 9 15 3 6 y8_q9 = true := by decide

theorem q9_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 9) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 9 - k_in)
    (hin : k_in - r2_in ≤ min 15 6) (hext : (9 - k_in) - r2_ext ≤ 3) :
    0 ≤ profileDot 9 k_in r2_in r2_ext y8_q9 :=
  profileDot_nonneg_of_allProfilesNonneg q9_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q9_slope_eq : eightClassSlopeOrd 15 3 35 y8_q9 = -591 := by decide
theorem q9_intercept_eq : eightClassInterceptOrd 15 3 y8_q9 = -12213 := by decide

theorem q9_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 15 3 35 y8_q9 +
      eightClassInterceptOrd 15 3 y8_q9) < 0 := by
  rw [q9_slope_eq, q9_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-591) (-12213) (by omega) (by omega)

theorem q9_density : ((18 - 1 : ℚ) / 18) = 17 / 18 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 10` (STS(15)_a6 + E5, lower bound `19/20`). -/
def y8_q10 : Fin 8 → ℤ := ![-24, 66, 9, -51, 0, 0, 8, 8]

theorem q10_profiles_nonneg_bool : allProfilesNonneg 10 15 5 6 y8_q10 = true := by decide

theorem q10_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 10) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 10 - k_in)
    (hin : k_in - r2_in ≤ min 15 6) (hext : (10 - k_in) - r2_ext ≤ 5) :
    0 ≤ profileDot 10 k_in r2_in r2_ext y8_q10 :=
  profileDot_nonneg_of_allProfilesNonneg q10_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q10_slope_eq : eightClassSlopeOrd 15 5 35 y8_q10 = -1065 := by decide
theorem q10_intercept_eq : eightClassInterceptOrd 15 5 y8_q10 = -30585 := by decide

theorem q10_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 15 5 35 y8_q10 +
      eightClassInterceptOrd 15 5 y8_q10) < 0 := by
  rw [q10_slope_eq, q10_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-1065) (-30585) (by omega) (by omega)

theorem q10_density : ((20 - 1 : ℚ) / 20) = 19 / 20 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 11` (STS(21)_a8 + E2, lower bound `22/23`). -/
def y8_q11 : Fin 8 → ℤ := ![-2520, 12880, 2880, -33705, -3276, -3276, 0, 48300]

theorem q11_profiles_nonneg_bool : allProfilesNonneg 11 21 2 8 y8_q11 = true := by decide

theorem q11_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 11) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 11 - k_in)
    (hin : k_in - r2_in ≤ min 21 8) (hext : (11 - k_in) - r2_ext ≤ 2) :
    0 ≤ profileDot 11 k_in r2_in r2_ext y8_q11 :=
  profileDot_nonneg_of_allProfilesNonneg q11_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q11_slope_eq : eightClassSlopeOrd 21 2 70 y8_q11 = -347382 := by decide
theorem q11_intercept_eq : eightClassInterceptOrd 21 2 y8_q11 = -11858994 := by decide

theorem q11_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 21 2 70 y8_q11 +
      eightClassInterceptOrd 21 2 y8_q11) < 0 := by
  rw [q11_slope_eq, q11_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-347382) (-11858994) (by omega) (by omega)

theorem q11_density : ((23 - 1 : ℚ) / 23) = 22 / 23 := by norm_num

/-- Exact 8-class dual certificate `y8` for `q = 12` (STS(21)_a8 + E4, lower bound `24/25`). -/
def y8_q12 : Fin 8 → ℤ := ![-270, 1215, 227, -2083, -255, -255, 1584, 1584]

theorem q12_profiles_nonneg_bool : allProfilesNonneg 12 21 4 8 y8_q12 = true := by decide

theorem q12_profileDot_nonneg (k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ 12) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ 12 - k_in)
    (hin : k_in - r2_in ≤ min 21 8) (hext : (12 - k_in) - r2_ext ≤ 4) :
    0 ≤ profileDot 12 k_in r2_in r2_ext y8_q12 :=
  profileDot_nonneg_of_allProfilesNonneg q12_profiles_nonneg_bool k_in r2_in r2_ext hk h1 h2 hin hext

theorem q12_slope_eq : eightClassSlopeOrd 21 4 70 y8_q12 = -53136 := by decide
theorem q12_intercept_eq : eightClassInterceptOrd 21 4 y8_q12 = -998748 := by decide

theorem q12_target_neg_all_s :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd 21 4 70 y8_q12 +
      eightClassInterceptOrd 21 4 y8_q12) < 0 := by
  rw [q12_slope_eq, q12_intercept_eq]
  exact ordered_target_neg_for_all_s_ge_two (-53136) (-998748) (by omega) (by omega)

theorem q12_density : ((25 - 1 : ℚ) / 25) = 24 / 25 := by norm_num

end WitnessesQ5toQ12

end FractionalCliqueThreshold
