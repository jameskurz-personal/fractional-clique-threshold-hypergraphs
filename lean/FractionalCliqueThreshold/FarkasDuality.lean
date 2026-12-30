module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Hypergraph Fractional Clique Decompositions and Farkas Dual Certificates

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes:
1. Fractional $K_q^{(r)}$-decompositions of finite $r$-uniform hypergraphs (`IsFractionalCliqueDecomp`).
2. The Hypergraph Farkas Dual Certificate Theorem (`no_fractional_decomp_of_dual`): any edge weighting
   $y$ that is nonnegative on every allowed $q$-clique and strictly negative in total over $E(H)$
   unconditionally certifies non-existence of a fractional $K_q^{(r)}$-decomposition.
3. The 8-class profile count identity for disjoint-union blow-ups $B_0 \sqcup E_t$, exact ordered
   target negativity for all finite part sizes $s \ge 2$, and the blow-up minimum codegree lower bound.
-/

@[expose] public section

namespace FractionalCliqueThreshold

open Finset BigOperators

section GeneralHypergraph

variable {V : Type*} [DecidableEq V]

/-- The set of `r`-subsets of a clique `Q`. -/
def cliqueHyperedges (r : ℕ) (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard r

/-- `Q` is an allowed `q`-clique in the `r`-uniform hypergraph `H` if `|Q| = q` and every
`r`-subset of `Q` belongs to `H`. -/
def IsAllowedClique (r q : ℕ) (H : Finset (Finset V)) (Q : Finset V) : Prop :=
  Q.card = q ∧ cliqueHyperedges r Q ⊆ H

/-- A fractional `K_q^(r)`-decomposition of `H` is a finite collection `𝒞` of allowed `q`-cliques
with nonnegative real weights `w : Finset V → ℝ` summing to `1` on every edge `e ∈ H`. -/
def IsFractionalCliqueDecomp (r q : ℕ) (H : Finset (Finset V))
    (𝒞 : Finset (Finset V)) (w : Finset V → ℝ) : Prop :=
  (∀ Q ∈ 𝒞, IsAllowedClique r q H Q) ∧
  (∀ Q ∈ 𝒞, 0 ≤ w Q) ∧
  (∀ e ∈ H, (∑ Q ∈ 𝒞 with e ∈ cliqueHyperedges r Q, w Q) = 1)

/-- **Hypergraph Farkas Dual Certificate Theorem.**
If an edge weighting `y : Finset V → ℝ` has nonnegative total weight on every allowed `q`-clique
of `H` and strictly negative total weight over `H`, then `H` admits no fractional
`K_q^(r)`-decomposition. -/
theorem no_fractional_decomp_of_dual {r q : ℕ} {H : Finset (Finset V)}
    (y : Finset V → ℝ)
    (h_nonneg : ∀ Q : Finset V, IsAllowedClique r q H Q →
      0 ≤ ∑ e ∈ cliqueHyperedges r Q, y e)
    (h_neg : ∑ e ∈ H, y e < 0) :
    ¬ ∃ (𝒞 : Finset (Finset V)) (w : Finset V → ℝ), IsFractionalCliqueDecomp r q H 𝒞 w := by
  rintro ⟨𝒞, w, h_cliques, h_w_nonneg, h_cover⟩
  have h_lhs_eq : ∑ e ∈ H, y e =
      ∑ Q ∈ 𝒞, w Q * ∑ e ∈ cliqueHyperedges r Q, y e := by
    calc
      ∑ e ∈ H, y e
          = ∑ e ∈ H, (∑ Q ∈ 𝒞 with e ∈ cliqueHyperedges r Q, w Q) * y e := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [h_cover e he, one_mul]
      _ = ∑ e ∈ H, ∑ Q ∈ 𝒞, if e ∈ cliqueHyperedges r Q then w Q * y e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ Q ∈ 𝒞, ∑ e ∈ H, if e ∈ cliqueHyperedges r Q then w Q * y e else 0 :=
            Finset.sum_comm
      _ = ∑ Q ∈ 𝒞, ∑ e ∈ cliqueHyperedges r Q, w Q * y e := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext e
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun he => (h_cliques Q hQ).2 he
      _ = ∑ Q ∈ 𝒞, w Q * ∑ e ∈ cliqueHyperedges r Q, y e := by
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum]
  have h_rhs_nonneg : 0 ≤ ∑ Q ∈ 𝒞, w Q * ∑ e ∈ cliqueHyperedges r Q, y e := by
    refine Finset.sum_nonneg fun Q hQ => ?_
    exact mul_nonneg (h_w_nonneg Q hQ) (h_nonneg Q (h_cliques Q hQ))
  linarith

/-- Integer-valued specialization of the Hypergraph Farkas Dual Certificate Theorem. -/
theorem no_fractional_decomp_of_int_dual {r q : ℕ} {H : Finset (Finset V)}
    (y : Finset V → ℤ)
    (h_nonneg : ∀ Q : Finset V, IsAllowedClique r q H Q →
      0 ≤ ∑ e ∈ cliqueHyperedges r Q, y e)
    (h_neg : ∑ e ∈ H, y e < 0) :
    ¬ ∃ (𝒞 : Finset (Finset V)) (w : Finset V → ℝ), IsFractionalCliqueDecomp r q H 𝒞 w := by
  refine no_fractional_decomp_of_dual (fun e => (y e : ℝ)) ?_ ?_
  · intro Q hQ
    have h1 := h_nonneg Q hQ
    exact_mod_cast h1
  · exact_mod_cast h_neg

end GeneralHypergraph

section BlowUpProfileAlgebra

/-- Exact finite-`s` negativity criterion: if `slope_ord < 0` and `2 * slope_ord + intercept_ord < 0`,
then the finite ordered blow-up target `s^2 * (s * slope_ord + intercept_ord)` is strictly negative
for every balanced part size `s ≥ 2`. -/
theorem ordered_target_neg_for_all_s_ge_two (slope_ord intercept_ord : ℤ)
    (h_slope : slope_ord < 0)
    (h_two : 2 * slope_ord + intercept_ord < 0) :
    ∀ s : ℕ, 2 ≤ s → (s : ℤ) ^ 2 * ((s : ℤ) * slope_ord + intercept_ord) < 0 := by
  intro s hs
  have hs_ge2 : (2 : ℤ) ≤ (s : ℤ) := by omega
  have h_sq_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by positivity
  have h_lin_neg : (s : ℤ) * slope_ord + intercept_ord < 0 := by
    have h_mul : (s : ℤ) * slope_ord ≤ 2 * slope_ord :=
      mul_le_mul_of_nonpos_right hs_ge2 (le_of_lt h_slope)
    linarith
  exact mul_neg_of_pos_of_neg h_sq_pos h_lin_neg

/-- Helper: `2 * n.choose 2 = n * (n - 1)`. -/
private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- Helper: `6 * n.choose 3 = n * (n - 1) * (n - 2)`. -/
private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two k
    rcases k with _ | _ | m
    · decide
    · decide
    · change 6 * ((m + 2).choose 2 + (m + 2).choose 3) = (m + 3) * (m + 2) * (m + 1)
      have h2' : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by simpa using h2
      have ih' : 6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by simpa using ih
      nlinarith

/-- Helper: `2 * r ≤ n → r ≤ n.choose 2`. -/
private lemma le_choose_two_of_two_mul_le {n r : ℕ} (h : 2 * r ≤ n) : r ≤ n.choose 2 := by
  have h2 := two_mul_choose_two n
  rcases n with _ | _ | k
  · omega
  · omega
  · have : (k + 2) - 1 = k + 1 := by omega
    nlinarith

/-- Helper: `2 * r ≤ n → 3 ≤ n → r * (n - 2) ≤ n.choose 3`. -/
private lemma mul_sub_two_le_choose_three {n r : ℕ} (h1 : 2 * r ≤ n) (h3 : 3 ≤ n) :
    r * (n - 2) ≤ n.choose 3 := by
  have h6 := six_mul_choose_three n
  have h_a : 6 * r ≤ n * (n - 1) := by
    by_cases hn3 : n = 3
    · subst hn3; omega
    · have : 3 ≤ n - 1 := by omega
      nlinarith
  have h_b : 6 * r * (n - 2) ≤ n * (n - 1) * (n - 2) := Nat.mul_le_mul_right (n - 2) h_a
  nlinarith

/-- Elementary Vandermonde identity at degree 2. -/
private lemma vandermonde_choose_two (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ m ih =>
    have h : a + (m + 1) = (a + m) + 1 := by omega
    rw [h, Nat.choose_succ_succ (a + m) 1, Nat.choose_succ_succ m 1]
    simp only [Nat.choose_one_right]
    nlinarith

/-- Elementary Vandermonde identity at degree 3. -/
private lemma vandermonde_choose_three (a b : ℕ) :
    a.choose 3 + a.choose 2 * b + a * b.choose 2 + b.choose 3 = (a + b).choose 3 := by
  induction b with
  | zero => simp
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (a + k) 2, Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1]
    have h2 := vandermonde_choose_two a k
    simp only [Nat.choose_one_right]
    nlinarith

/-- The 8-tuple of unordered triple counts induced by a `q`-clique in the blow-up of `B₀ ⊔ E_t`
having `k_in` vertices in `B₀` (with `r2_in` repeated label pairs), and `k_ext = q - k_in` vertices
in `E_t` (with `r2_ext` repeated label pairs). -/
def profileCounts (q k_in r2_in r2_ext : ℕ) : Fin 8 → ℕ :=
  let k_ext := q - k_in
  let c_in_rep := if k_in ≥ 3 then r2_in * (k_in - 2) else 0
  let c_in_dist := if k_in ≥ 3 then k_in.choose 3 - c_in_rep else 0
  let c_cross21 := (k_in.choose 2 - r2_in) * k_ext
  let c_cross21r := r2_in * k_ext
  let c_cross12 := k_in * (k_ext.choose 2 - r2_ext)
  let c_cross12r := k_in * r2_ext
  let c_ext_rep := if k_ext ≥ 3 then r2_ext * (k_ext - 2) else 0
  let c_ext_dist := if k_ext ≥ 3 then k_ext.choose 3 - c_ext_rep else 0
  ![c_in_dist, c_in_rep, c_cross21, c_cross21r, c_cross12, c_cross12r, c_ext_dist, c_ext_rep]

/-- Weighted inner product of an 8-class profile with an integer dual vector `y8`. -/
def profileDot (q k_in r2_in r2_ext : ℕ) (y8 : Fin 8 → ℤ) : ℤ :=
  ∑ i : Fin 8, ((profileCounts q k_in r2_in r2_ext i : ℕ) : ℤ) * y8 i

/-- Exact Vandermonde partition identity: for any valid profile (`k_in ≤ q`, `2 * r2_in ≤ k_in`,
`2 * r2_ext ≤ q - k_in`), the 8 profile counts sum to `q.choose 3`. -/
theorem profileCounts_sum_eq_choose3 (q k_in r2_in r2_ext : ℕ)
    (hk : k_in ≤ q) (h1 : 2 * r2_in ≤ k_in) (h2 : 2 * r2_ext ≤ q - k_in) :
    ∑ i : Fin 8, profileCounts q k_in r2_in r2_ext i = q.choose 3 := by
  have hq : k_in + (q - k_in) = q := Nat.add_sub_of_le hk
  have h_in_le : r2_in ≤ k_in.choose 2 := le_choose_two_of_two_mul_le h1
  have h_ext_le : r2_ext ≤ (q - k_in).choose 2 := le_choose_two_of_two_mul_le h2
  have h_c1 :
      (if k_in ≥ 3 then k_in.choose 3 - (if k_in ≥ 3 then r2_in * (k_in - 2) else 0) else 0) +
      (if k_in ≥ 3 then r2_in * (k_in - 2) else 0) = k_in.choose 3 := by
    split_ifs with h3
    · exact Nat.sub_add_cancel (mul_sub_two_le_choose_three h1 h3)
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  have h_c2 : (k_in.choose 2 - r2_in) * (q - k_in) + r2_in * (q - k_in) =
      k_in.choose 2 * (q - k_in) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h_in_le]
  have h_c3 : k_in * ((q - k_in).choose 2 - r2_ext) + k_in * r2_ext =
      k_in * (q - k_in).choose 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h_ext_le]
  have h_c4 :
      (if q - k_in ≥ 3 then (q - k_in).choose 3 -
        (if q - k_in ≥ 3 then r2_ext * (q - k_in - 2) else 0) else 0) +
      (if q - k_in ≥ 3 then r2_ext * (q - k_in - 2) else 0) = (q - k_in).choose 3 := by
    split_ifs with h3
    · exact Nat.sub_add_cancel (mul_sub_two_le_choose_three h2 h3)
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  have h_vand := vandermonde_choose_three k_in (q - k_in)
  rw [hq] at h_vand
  simp only [Fin.sum_univ_eight, profileCounts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  omega

/-- Exact ordered 8-class coefficients for the blow-up `H_s` of `B₀ ⊔ E_t` (where `|B₀| = eB0`):
`6 * ∑_{e ∈ E(H_s)} y(e) = s^2 * (s * slope_ord + intercept_ord)`. -/
def eightClassSlopeOrd (m0 t eB0 : ℕ) (y8 : Fin 8 → ℤ) : ℤ :=
  (6 * (m0.choose 3 - eB0) : ℤ) * y8 0 +
  (3 * m0 * (m0 - 1) : ℤ) * y8 1 +
  (6 * m0.choose 2 * t : ℤ) * y8 2 +
  (3 * m0 * t : ℤ) * y8 3 +
  (6 * m0 * t.choose 2 : ℤ) * y8 4 +
  (3 * m0 * t : ℤ) * y8 5 +
  (6 * t.choose 3 : ℤ) * y8 6 +
  (3 * t * (t - 1) : ℤ) * y8 7

/-- Exact ordered intercept coefficient for the blow-up `H_s` of `B₀ ⊔ E_t`. -/
def eightClassInterceptOrd (m0 t : ℕ) (y8 : Fin 8 → ℤ) : ℤ :=
  -((3 * m0 * (m0 - 1) : ℤ) * y8 1 +
    (3 * m0 * t : ℤ) * y8 3 +
    (3 * m0 * t : ℤ) * y8 5 +
    (3 * t * (t - 1) : ℤ) * y8 7)

/-- Exact algebraic identity linking the unordered blow-up edge counts at part size `s ≥ 1`
to the factored polynomial `s^2 * (s * slope_ord + intercept_ord)`. -/
theorem eightClass_ordered_total_eq (m0 t eB0 s : ℕ) (y8 : Fin 8 → ℤ)
    (hs : 1 ≤ s) (heB0 : eB0 ≤ m0.choose 3) (hm0 : 1 ≤ m0) (ht : 1 ≤ t) :
    6 * (((m0.choose 3 - eB0 : ℕ) : ℤ) * (s : ℤ) ^ 3 * y8 0 +
         ((m0 * (m0 - 1) : ℕ) : ℤ) * ((s.choose 2 : ℕ) : ℤ) * (s : ℤ) * y8 1 +
         ((m0.choose 2 * t : ℕ) : ℤ) * (s : ℤ) ^ 3 * y8 2 +
         ((m0 * t : ℕ) : ℤ) * ((s.choose 2 : ℕ) : ℤ) * (s : ℤ) * y8 3 +
         ((m0 * t.choose 2 : ℕ) : ℤ) * (s : ℤ) ^ 3 * y8 4 +
         ((m0 * t : ℕ) : ℤ) * ((s.choose 2 : ℕ) : ℤ) * (s : ℤ) * y8 5 +
         ((t.choose 3 : ℕ) : ℤ) * (s : ℤ) ^ 3 * y8 6 +
         ((t * (t - 1) : ℕ) : ℤ) * ((s.choose 2 : ℕ) : ℤ) * (s : ℤ) * y8 7)
    = (s : ℤ) ^ 2 * ((s : ℤ) * eightClassSlopeOrd m0 t eB0 y8 +
        eightClassInterceptOrd m0 t y8) := by
  have h_ch2 : 2 * ((s.choose 2 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
    have hnat := two_mul_choose_two s
    zify [hs] at hnat
    linarith
  have h62 : 6 * ((s.choose 2 : ℕ) : ℤ) = 3 * (s : ℤ) * ((s : ℤ) - 1) := by linarith
  have h_sub_e : ((m0.choose 3 - eB0 : ℕ) : ℤ) = (m0.choose 3 : ℤ) - (eB0 : ℤ) :=
    Int.ofNat_sub heB0
  have h_sub_m : ((m0 - 1 : ℕ) : ℤ) = (m0 : ℤ) - 1 := Int.ofNat_sub hm0
  have h_sub_t : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub ht
  simp only [eightClassSlopeOrd, eightClassInterceptOrd, Nat.cast_mul, h_sub_e, h_sub_m, h_sub_t]
  linear_combination
    (((m0 : ℤ) * ((m0 : ℤ) - 1)) * (s : ℤ) * y8 1 +
     ((m0 : ℤ) * (t : ℤ)) * (s : ℤ) * y8 3 +
     ((m0 : ℤ) * (t : ℤ)) * (s : ℤ) * y8 5 +
     ((t : ℤ) * ((t : ℤ) - 1)) * (s : ℤ) * y8 7) * h62

/-- Blow-up minimum codegree lower bound: if a base 3-graph on `m` labels has maximum pair
missing-codegree at most `D` (including monochromatic triples), then in the balanced `s`-blow-up
on `N = m * s` vertices, every pair of distinct vertices has at most `D * s` missing completions
and therefore codegree at least `N - 2 - D * s = (m - D) * s - 2`. -/
theorem blowup_min_codegree (m D s miss : ℕ) (hmiss : miss ≤ D * s) :
    (m - D) * s - 2 ≤ m * s - 2 - miss := by
  have h1 : (m - D) * s = m * s - D * s := Nat.sub_mul m D s
  omega

end BlowUpProfileAlgebra

end FractionalCliqueThreshold
