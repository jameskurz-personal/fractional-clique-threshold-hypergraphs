module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Algebraic Core of Exact Correction and Degree-$r$ Hypercontractivity

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes the deterministic algebraic identities and moment-ball inequalities
underlying Section G ($r = 3$) and Section 8 ($r \ge 4$) of the manuscript:
1. Exact reciprocal linear cancellation identity (`exact_reciprocal_residual`).
2. Exact nonnegative correction weight identity (`exact_correction_mass_identity`): scaling the
   sign-moment mixture by `2^r * c / ρ^r` yields exact edge mass `d_e` on every present `r`-edge.
3. Exact `q`-subset resampling mass-preservation identity (`q_subset_resampling_preserves_mass`).
4. Hypercontractivity fourth-moment step (`hypercontractivity_step`) and exact Hölder $L^1$–$L^2$–$L^4$
   interpolation (`holder_l1_l2_l4`, `pos_part_mean_lower_bound`), proving that any mean-zero
   unit-$L^2$ Boolean polynomial with `E[P^4] ≤ 3^(2r)` has `E[P_+] ≥ 1 / (2 * 3^r)`.
-/

@[expose] public section

namespace FractionalCliqueThreshold

open Finset BigOperators

section ExactCorrectionIdentities

/-- **Exact Reciprocal Residual Identity** (Section G / Section 8):
For any `1 + A ≠ 0` and any removed linear approximation `M`,
`d / (1 + A) - 1 + M = (d - 1) / (1 + A) - (A - M) + A^2 / (1 + A)`. -/
theorem exact_reciprocal_residual (d A M : ℝ) (hA : 1 + A ≠ 0) :
    d / (1 + A) - 1 + M = (d - 1) / (1 + A) - (A - M) + A ^ 2 / (1 + A) := by
  field_simp [hA]
  ring

/-- **Exact Nonnegative Correction Weight Identity** (Section G / Section 8):
If an edge `e` has base inclusion probability `Pr(e ⊆ K) = ρ^r * a_e`, conditional inclusion
probability `2^(-r) * d_e / (c * a_e)` under the sign-moment law, and the mixture is scaled
by `2^r * c / ρ^r`, then its exact resulting weight is `d_e`. -/
theorem exact_correction_mass_identity (r : ℕ) (ρ c a_e d_e : ℝ)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (ha : a_e ≠ 0) :
    (ρ ^ r * a_e) * ((2 : ℝ)⁻¹ ^ r * d_e / (c * a_e)) * ((2 : ℝ) ^ r * c / ρ ^ r) = d_e := by
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hρr : ρ ^ r ≠ 0 := pow_ne_zero r hρ
  rw [inv_pow]
  field_simp [h2, hρr, hc, ha]

/-- **Double-Counting Binomial Identity for `q`-Subset Resampling**:
For `r ≤ q ≤ k`, `k.choose r * (k - r).choose (q - r) = k.choose q * q.choose r`. -/
theorem choose_resampling_identity (k q r : ℕ) (hrq : r ≤ q) (hqk : q ≤ k) :
    k.choose r * (k - r).choose (q - r) = k.choose q * q.choose r := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hqk
  have h2 := Nat.choose_mul_factorial_mul_factorial hrq
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hrq hqk)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hqk r)
  have hsub : k - r - (q - r) = k - q := by omega
  rw [hsub] at h4
  have hpos1 : 0 < r.factorial := Nat.factorial_pos r
  have hpos2 : 0 < (q - r).factorial := Nat.factorial_pos (q - r)
  have hpos3 : 0 < (k - q).factorial := Nat.factorial_pos (k - q)
  have hpos4 : 0 < q.factorial := Nat.factorial_pos q
  have hpos5 : 0 < (k - r).factorial := Nat.factorial_pos (k - r)
  have h_eq :
      (k.choose r * (k - r).choose (q - r)) * (r.factorial * (q - r).factorial * (k - q).factorial) =
      (k.choose q * q.choose r) * (r.factorial * (q - r).factorial * (k - q).factorial) := by
    calc
      (k.choose r * (k - r).choose (q - r)) * (r.factorial * (q - r).factorial * (k - q).factorial)
          = k.choose r * r.factorial * ((k - r).choose (q - r) * (q - r).factorial * (k - q).factorial) := by ring
      _ = k.choose r * r.factorial * (k - r).factorial := by rw [h4]
      _ = k.factorial := h3
      _ = k.choose q * q.factorial * (k - q).factorial := h1.symm
      _ = k.choose q * (q.choose r * r.factorial * (q - r).factorial) * (k - q).factorial := by rw [← h2]
      _ = (k.choose q * q.choose r) * (r.factorial * (q - r).factorial * (k - q).factorial) := by ring
  have hpos : 0 < r.factorial * (q - r).factorial * (k - q).factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos h_eq

/-- **Exact `q`-Subset Resampling Mass Preservation**:
Replacing a clique `R` of size `k ≥ q ≥ r` by the uniform distribution on its `q`-subsets,
scaled by `k.choose r / q.choose r`, preserves the exact weight of every `r`-edge inside `R`. -/
theorem q_subset_resampling_preserves_mass (k q r : ℕ) (hrq : r ≤ q) (hqk : q ≤ k) :
    (((k - r).choose (q - r) : ℝ) / (k.choose q : ℝ)) *
      ((k.choose r : ℝ) / (q.choose r : ℝ)) = 1 := by
  have h1 : 0 < k.choose q := Nat.choose_pos hqk
  have h2 : 0 < q.choose r := Nat.choose_pos hrq
  have h1r : (k.choose q : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2r : (q.choose r : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have hid : ((k.choose r : ℝ) * ((k - r).choose (q - r) : ℝ)) =
      (k.choose q : ℝ) * (q.choose r : ℝ) := by
    exact_mod_cast choose_resampling_identity k q r hrq hqk
  field_simp [h1r, h2r]
  linarith

end ExactCorrectionIdentities

section HypercontractivityAndSignBall

/-- Pointwise fourth-power average over a fair sign `s ∈ {-1, +1}`. -/
theorem fair_sign_fourth_power_avg (u v : ℝ) :
    ((u + v) ^ 4 + (u - v) ^ 4) / 2 = u ^ 4 + 6 * (u ^ 2 * v ^ 2) + v ^ 4 := by
  ring

/-- **Cauchy–Schwarz on Finite Sums** in squared form:
`(∑ x_i y_i)^2 ≤ (∑ x_i^2) * (∑ y_i^2)`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

/-- **Hypercontractivity Induction Step** (Section G / Section 8):
For any finite sample space `Ω` and functions `U, V : Ω → ℝ`,
let `S4(f) = ∑ ω, f ω ^ 4`. Then the fair-sign average fourth moment satisfies
`√(S4_avg(U ± V)) ≤ √(S4 U) + 3 * √(S4 V)`. -/
theorem hypercontractivity_step {Ω : Type*} (s : Finset Ω) (U V : Ω → ℝ) :
    Real.sqrt (∑ ω ∈ s, ((U ω + V ω) ^ 4 + (U ω - V ω) ^ 4) / 2) ≤
      Real.sqrt (∑ ω ∈ s, U ω ^ 4) + 3 * Real.sqrt (∑ ω ∈ s, V ω ^ 4) := by
  have hU4 : 0 ≤ ∑ ω ∈ s, U ω ^ 4 := Finset.sum_nonneg fun ω _ => by positivity
  have hV4 : 0 ≤ ∑ ω ∈ s, V ω ^ 4 := Finset.sum_nonneg fun ω _ => by positivity
  have h_cs : (∑ ω ∈ s, U ω ^ 2 * V ω ^ 2) ^ 2 ≤
      (∑ ω ∈ s, U ω ^ 4) * (∑ ω ∈ s, V ω ^ 4) := by
    have h := finset_cauchy_schwarz_sq s (fun ω => U ω ^ 2) (fun ω => V ω ^ 2)
    have hsq4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
    simp_rw [hsq4] at h
    exact h
  have h_cross : ∑ ω ∈ s, U ω ^ 2 * V ω ^ 2 ≤
      Real.sqrt (∑ ω ∈ s, U ω ^ 4) * Real.sqrt (∑ ω ∈ s, V ω ^ 4) := by
    rw [← Real.sqrt_mul hU4]
    exact Real.le_sqrt_of_sq_le h_cs
  have h_expand : ∑ ω ∈ s, ((U ω + V ω) ^ 4 + (U ω - V ω) ^ 4) / 2 =
      (∑ ω ∈ s, U ω ^ 4) + 6 * (∑ ω ∈ s, U ω ^ 2 * V ω ^ 2) + (∑ ω ∈ s, V ω ^ 4) := by
    simp_rw [fair_sign_fourth_power_avg, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_rhs_nonneg : 0 ≤ Real.sqrt (∑ ω ∈ s, U ω ^ 4) + 3 * Real.sqrt (∑ ω ∈ s, V ω ^ 4) := by
    positivity
  refine Real.sqrt_le_iff.mpr ⟨h_rhs_nonneg, ?_⟩
  rw [h_expand]
  have hsq : (Real.sqrt (∑ ω ∈ s, U ω ^ 4) + 3 * Real.sqrt (∑ ω ∈ s, V ω ^ 4)) ^ 2 =
      (∑ ω ∈ s, U ω ^ 4) +
      6 * (Real.sqrt (∑ ω ∈ s, U ω ^ 4) * Real.sqrt (∑ ω ∈ s, V ω ^ 4)) +
      9 * (∑ ω ∈ s, V ω ^ 4) := by
    have hu := Real.sq_sqrt hU4
    have hv := Real.sq_sqrt hV4
    nlinarith
  rw [hsq]
  linarith

/-- **Exact Finite $L^1$–$L^2$–$L^4$ Hölder Interpolation**:
For any finite set `s` and real function `P : Ω → ℝ`,
`(∑ |P|)^2 * (∑ P^4) ≥ (∑ P^2)^3`. -/
theorem holder_l1_l2_l4 {Ω : Type*} (s : Finset Ω) (P : Ω → ℝ) :
    (∑ ω ∈ s, P ω ^ 2) ^ 3 ≤ (∑ ω ∈ s, |P ω|) ^ 2 * (∑ ω ∈ s, P ω ^ 4) := by
  have h1 : (∑ ω ∈ s, P ω ^ 2) ^ 2 ≤ (∑ ω ∈ s, |P ω|) * (∑ ω ∈ s, |P ω| ^ 3) := by
    have h := finset_cauchy_schwarz_sq s
      (fun ω => Real.sqrt |P ω|) (fun ω => Real.sqrt |P ω| * |P ω|)
    have hlhs : ∑ ω ∈ s, Real.sqrt |P ω| * (Real.sqrt |P ω| * |P ω|) = ∑ ω ∈ s, P ω ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have habs : 0 ≤ |P ω| := abs_nonneg _
      calc
        Real.sqrt |P ω| * (Real.sqrt |P ω| * |P ω|)
            = (Real.sqrt |P ω| * Real.sqrt |P ω|) * |P ω| := by ring
        _ = |P ω| * |P ω| := by rw [Real.mul_self_sqrt habs]
        _ = P ω ^ 2 := by rw [← sq, sq_abs]
    have hrhs1 : ∑ ω ∈ s, (Real.sqrt |P ω|) ^ 2 = ∑ ω ∈ s, |P ω| := by
      refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : ∑ ω ∈ s, (Real.sqrt |P ω| * |P ω|) ^ 2 = ∑ ω ∈ s, |P ω| ^ 3 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have h2 : (∑ ω ∈ s, |P ω| ^ 3) ^ 2 ≤ (∑ ω ∈ s, P ω ^ 2) * (∑ ω ∈ s, P ω ^ 4) := by
    have h := finset_cauchy_schwarz_sq s (fun ω => |P ω|) (fun ω => P ω ^ 2)
    have hlhs : ∑ ω ∈ s, |P ω| * P ω ^ 2 = ∑ ω ∈ s, |P ω| ^ 3 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← sq_abs (P ω)]; ring
    have hrhs1 : ∑ ω ∈ s, |P ω| ^ 2 = ∑ ω ∈ s, P ω ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => sq_abs _
    have hrhs2 : ∑ ω ∈ s, (P ω ^ 2) ^ 2 = ∑ ω ∈ s, P ω ^ 4 := by
      refine Finset.sum_congr rfl fun ω _ => by ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have hP2_nonneg : 0 ≤ ∑ ω ∈ s, P ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : ∑ ω ∈ s, P ω ^ 2 = 0
  · rw [hzero, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  · have hP2_pos : 0 < ∑ ω ∈ s, P ω ^ 2 := lt_of_le_of_ne hP2_nonneg (Ne.symm hzero)
    have h_step : (∑ ω ∈ s, P ω ^ 2) ^ 4 ≤
        (∑ ω ∈ s, |P ω|) ^ 2 * ((∑ ω ∈ s, P ω ^ 2) * (∑ ω ∈ s, P ω ^ 4)) := by
      have h1_sq : ((∑ ω ∈ s, P ω ^ 2) ^ 2) ^ 2 ≤
          ((∑ ω ∈ s, |P ω|) * (∑ ω ∈ s, |P ω| ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h_mul : (∑ ω ∈ s, |P ω|) ^ 2 * (∑ ω ∈ s, |P ω| ^ 3) ^ 2 ≤
          (∑ ω ∈ s, |P ω|) ^ 2 * ((∑ ω ∈ s, P ω ^ 2) * (∑ ω ∈ s, P ω ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      calc
        (∑ ω ∈ s, P ω ^ 2) ^ 4 = ((∑ ω ∈ s, P ω ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ ω ∈ s, |P ω|) * (∑ ω ∈ s, |P ω| ^ 3)) ^ 2 := h1_sq
        _ = (∑ ω ∈ s, |P ω|) ^ 2 * (∑ ω ∈ s, |P ω| ^ 3) ^ 2 := by ring
        _ ≤ (∑ ω ∈ s, |P ω|) ^ 2 * ((∑ ω ∈ s, P ω ^ 2) * (∑ ω ∈ s, P ω ^ 4)) := h_mul
    nlinarith

/-- **Degree-`r` Sign-Ball Positive-Part Lower Bound** (Section G / Section 8):
If `P : Ω → ℝ` on a nonempty finite uniform space `s` has mean `0`, unit second moment
`(∑ P^2) / |s| = 1`, and fourth moment `(∑ P^4) / |s| ≤ 3^(2r)`, then its positive part
`P_+ = max(P, 0)` has mean at least `1 / (2 * 3^r)`. -/
theorem pos_part_mean_lower_bound {Ω : Type*} (s : Finset Ω) (r : ℕ) (P : Ω → ℝ)
    (hs : s.Nonempty)
    (h_mean : ∑ ω ∈ s, P ω = 0)
    (h_l2 : (∑ ω ∈ s, P ω ^ 2) / (s.card : ℝ) = 1)
    (h_l4 : (∑ ω ∈ s, P ω ^ 4) / (s.card : ℝ) ≤ (3 : ℝ) ^ (2 * r)) :
    (1 : ℝ) / (2 * (3 : ℝ) ^ r) ≤ (∑ ω ∈ s, max (P ω) 0) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hsum2 : ∑ ω ∈ s, P ω ^ 2 = (s.card : ℝ) := by
    field_simp [hcard_ne] at h_l2
    linarith
  have hsum4 : ∑ ω ∈ s, P ω ^ 4 ≤ (s.card : ℝ) * (3 : ℝ) ^ (2 * r) := by
    rwa [div_le_iff₀ hcard_pos, mul_comm] at h_l4
  have h_interp := holder_l1_l2_l4 s P
  rw [hsum2] at h_interp
  have h_l1_nonneg : 0 ≤ ∑ ω ∈ s, |P ω| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have h_l1_sq : ((s.card : ℝ) / (3 : ℝ) ^ r) ^ 2 ≤ (∑ ω ∈ s, |P ω|) ^ 2 := by
    have hmul : (s.card : ℝ) ^ 3 ≤
        (∑ ω ∈ s, |P ω|) ^ 2 * ((s.card : ℝ) * (3 : ℝ) ^ (2 * r)) :=
      le_trans h_interp (mul_le_mul_of_nonneg_left hsum4 (sq_nonneg _))
    have h3sq : (3 : ℝ) ^ (2 * r) = ((3 : ℝ) ^ r) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [h3sq] at hmul
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos h_3r_pos)]
    have h_cancel : (s.card : ℝ) ^ 2 ≤ (∑ ω ∈ s, |P ω|) ^ 2 * ((3 : ℝ) ^ r) ^ 2 := by
      nlinarith
    linarith
  have h_l1 : (s.card : ℝ) / (3 : ℝ) ^ r ≤ ∑ ω ∈ s, |P ω| := by
    nlinarith [sq_nonneg ((∑ ω ∈ s, |P ω|) - (s.card : ℝ) / (3 : ℝ) ^ r)]
  have h_pos_eq : 2 * ∑ ω ∈ s, max (P ω) 0 = ∑ ω ∈ s, |P ω| := by
    have h_pt : ∀ ω, 2 * max (P ω) 0 = |P ω| + P ω := by
      intro ω
      rcases le_or_gt 0 (P ω) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right (le_of_lt h), abs_of_neg h]; ring
    calc
      2 * ∑ ω ∈ s, max (P ω) 0 = ∑ ω ∈ s, 2 * max (P ω) 0 := by rw [Finset.mul_sum]
      _ = ∑ ω ∈ s, (|P ω| + P ω) := Finset.sum_congr rfl fun ω _ => h_pt ω
      _ = (∑ ω ∈ s, |P ω|) + ∑ ω ∈ s, P ω := Finset.sum_add_distrib
      _ = ∑ ω ∈ s, |P ω| := by rw [h_mean, add_zero]
  rw [div_le_div_iff₀ (by positivity) hcard_pos]
  have h_l1' : (s.card : ℝ) ≤ (3 : ℝ) ^ r * ∑ ω ∈ s, |P ω| := by
    rwa [div_le_iff₀ h_3r_pos, mul_comm] at h_l1
  rw [← h_pos_eq] at h_l1'
  linarith

end HypercontractivityAndSignBall

end FractionalCliqueThreshold
