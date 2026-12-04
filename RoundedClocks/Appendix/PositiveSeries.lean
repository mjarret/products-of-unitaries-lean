/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Citations

/-! # The positive series of `𝒩`

The preamble of Appendix A: by the partial fractions of the cotangent (DLMF 4.22.3),
`𝒩(x) = ∑_{m ≥ 1} 2/(4π²m² - x²)` for `|x| < 2π`, so `𝒩(x) = ∑ₙ νₙ xⁿ` with every coefficient
`νₙ ≥ 0`. Here `multiplierCoeff n` is `νₙ`.
-/

@[expose] public section

open scoped BigOperators Real
open Real

noncomputable section

namespace RoundedClocks

/-- The coefficient of `x ^ (2 * k)` in the partial-fraction expansion of `𝒩`. -/
def multiplierEvenCoeff (k : ℕ) : ℝ :=
  ∑' m : ℕ, 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)

/-- The Taylor coefficients of `𝒩`; all odd coefficients vanish. -/
def multiplierCoeff (n : ℕ) : ℝ :=
  if Even n then multiplierEvenCoeff (n / 2) else 0

/-- Every pole `2π(m+1)` lies at or beyond `2π`. -/
theorem two_pi_le_pole (m : ℕ) : 2 * π ≤ 2 * π * (m + 1 : ℝ) := by
  exact le_mul_of_one_le_right Real.two_pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Each inverse-power sum defining an even coefficient converges. -/
theorem summable_multiplierEvenCoeff (k : ℕ) :
    Summable (fun m : ℕ ↦ 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)) := by
  have hs := (summable_pow_div_add (2 / (2 * π) ^ (2 * k + 2) : ℝ)
    (2 * k + 2) 1 (by omega)).of_norm
  simpa only [Nat.cast_one, mul_pow, div_div] using hs

/-- Every coefficient of the multiplier series is nonnegative. -/
theorem multiplierCoeff_nonneg (n : ℕ) : 0 ≤ multiplierCoeff n := by
  unfold multiplierCoeff multiplierEvenCoeff
  split_ifs
  · exact tsum_nonneg fun _ ↦ by positivity
  · exact le_rfl

/-- The even coefficients have their defining partial-fraction form. -/
theorem multiplierCoeff_even (k : ℕ) :
    multiplierCoeff (2 * k) = multiplierEvenCoeff k := by
  simp [multiplierCoeff]

/-- The odd coefficients vanish. -/
theorem multiplierCoeff_odd (k : ℕ) : multiplierCoeff (2 * k + 1) = 0 := by
  simp [multiplierCoeff]

/-- A single pole has the geometric expansion `2/(b² - x²) = ∑ₖ 2 x^{2k}/b^{2k+2}`. -/
theorem hasSum_multiplier_geometric {x b : ℝ} (hb : 0 < b) (hx : |x| < b) :
    HasSum (fun k : ℕ ↦ 2 / b ^ (2 * k + 2) * x ^ (2 * k))
      (2 / (b ^ 2 - x ^ 2)) := by
  have hr : |x / b| < 1 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_lt_one hb).mpr hx
  have hr2 : (x / b) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hr
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg (x / b)) hr2).mul_left (2 / b ^ 2)
  have ht (k : ℕ) : 2 / b ^ 2 * ((x / b) ^ 2) ^ k =
      2 / b ^ (2 * k + 2) * x ^ (2 * k) := by
    rw [← pow_mul, div_pow, pow_add]
    ring
  have he : 2 / b ^ 2 * (1 - (x / b) ^ 2)⁻¹ = 2 / (b ^ 2 - x ^ 2) := by
    rw [div_pow, one_sub_div (pow_ne_zero _ hb.ne'), inv_div]
    field_simp
  exact he ▸ hs.congr_fun (fun k ↦ (ht k).symm)

/-- The even coefficient at order `k` is bounded by its constant term and the first pole. -/
theorem multiplierEvenCoeff_le (k : ℕ) :
    multiplierEvenCoeff k ≤ multiplierEvenCoeff 0 / (2 * π) ^ (2 * k) := by
  have hterms (m : ℕ) :
      2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2) ≤
        (2 / (2 * π * (m + 1 : ℝ)) ^ 2) / (2 * π) ^ (2 * k) := by
    have hb : 0 < 2 * π * (m + 1 : ℝ) := by positivity
    have hbase : 2 * π ≤ 2 * π * (m + 1 : ℝ) := two_pi_le_pole m
    calc
      _ = (2 / (2 * π * (m + 1 : ℝ)) ^ 2) /
          (2 * π * (m + 1 : ℝ)) ^ (2 * k) := by
        rw [pow_add, div_mul_eq_div_div, div_right_comm]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ Real.two_pi_pos.le hbase _)
  have hsum := (summable_multiplierEvenCoeff k).tsum_le_tsum hterms
    ((summable_multiplierEvenCoeff 0).div_const ((2 * π) ^ (2 * k)))
  simpa only [multiplierEvenCoeff, Nat.mul_zero, zero_add, tsum_div_const] using hsum

/-- The even multiplier series converges for `|x| < 2π`. -/
theorem summable_multiplierEvenCoeff_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun k : ℕ ↦ multiplierEvenCoeff k * x ^ (2 * k)) := by
  have hr : |x / (2 * π)| < 1 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos]
    exact (div_lt_one Real.two_pi_pos).mpr hx
  have hr2 : (x / (2 * π)) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hr
  have hsum := (summable_geometric_of_lt_one (sq_nonneg (x / (2 * π))) hr2).mul_left
    (multiplierEvenCoeff 0)
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (tsum_nonneg fun _ ↦ by positivity)
      (Even.pow_nonneg (even_two_mul k) x))
    (fun k ↦ ?_) hsum
  calc
    _ ≤ (multiplierEvenCoeff 0 / (2 * π) ^ (2 * k)) * x ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (multiplierEvenCoeff_le k)
        (Even.pow_nonneg (even_two_mul k) x)
    _ = multiplierEvenCoeff 0 * ((x / (2 * π)) ^ 2) ^ k := by
      rw [← pow_mul, div_pow]
      ring

/-- Absolute convergence justifies interchanging the pole and Taylor sums. -/
theorem summable_multiplier_partialFraction_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun p : ℕ × ℕ ↦
      2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1)) := by
  apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
    2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1))
    (fun p ↦ mul_nonneg (by positivity) ((even_two_mul p.1).pow_nonneg x))).mpr
  constructor
  · intro k
    exact (summable_multiplierEvenCoeff k).mul_right (x ^ (2 * k))
  apply (summable_multiplierEvenCoeff_power hx).congr
  intro k
  change multiplierEvenCoeff k * x ^ (2 * k) = _
  exact tsum_mul_right.symm

/-- Absolute convergence permits the common pole/Taylor sum swap, with an arbitrary weight on
each pole. -/
theorem weighted_partialFraction_sum_swap (a : ℕ → ℝ) {x : ℝ} (hx : |x| < 2 * π)
    (hprod : Summable (fun p : ℕ × ℕ ↦ a p.2 *
      (2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1)))) :
    (∑' k : ℕ, (∑' m : ℕ,
      a m * (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2))) * x ^ (2 * k)) =
      ∑' m : ℕ, a m * (2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2)) := by
  simp_rw [← tsum_mul_right, mul_assoc]
  simp only [mul_assoc] at hprod
  rw [hprod.tsum_comm.symm]
  apply tsum_congr
  intro m
  simpa only [mul_assoc] using
    ((hasSum_multiplier_geometric (by positivity)
      (hx.trans_le (two_pi_le_pole m))).mul_left (a m)).tsum_eq

/-- Summing the geometric expansions recovers the cotangent pole sum. -/
theorem multiplierEvenCoeff_power_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    (∑' k : ℕ, multiplierEvenCoeff k * x ^ (2 * k)) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by
  simpa only [multiplierEvenCoeff, one_mul] using
    weighted_partialFraction_sum_swap (fun _ ↦ 1) hx (by
      simpa only [one_mul] using summable_multiplier_partialFraction_power hx)

/-- For `0 < |x| < 2π`, the half-argument `x/2` is not an integer multiple of `π`. -/
theorem div_two_ne_int_mul_pi {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) (n : ℤ) :
    (x : ℂ) / 2 ≠ n * (π : ℂ) := by
  have hn : x / 2 ≠ n * π := by
    intro he
    have he' : x = 2 * π * n := by linarith
    by_cases hz : n = 0
    · simp only [hz, Int.cast_zero, mul_zero] at he'
      exact hx0 he'
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      rw [he', abs_mul, abs_of_pos Real.two_pi_pos] at hx
      exact hx.not_ge (le_mul_of_one_le_right Real.two_pi_pos.le h1)
  exact_mod_cast hn

/-- Assuming DLMF 4.22.3, substituting `z = x/2` in DLMF 4.22.3 gives `𝒩(x) = ∑_{m ≥ 1} 2/(4π²m² -
x²)`. -/
theorem 𝒩_eq_partialFractions (dlmf_4_22_3 : DLMF_4_22_3)
    {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    𝒩 x = ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by
  have hc := dlmf_4_22_3 ((x : ℂ) / 2) (div_two_ne_int_mul_pi hx0 hx)
  have ht (m : ℕ) :
      2 / ((2 * (π : ℂ) * (m + 1 : ℂ)) ^ 2 - (x : ℂ) ^ 2) =
      -(1 / (((x : ℂ) / 2) ^ 2 - ((m + 1 : ℕ) : ℂ) ^ 2 * (π : ℂ) ^ 2)) / 2 := by
    push_cast
    have he : ((x : ℂ) / 2) ^ 2 - (m + 1 : ℂ) ^ 2 * (π : ℂ) ^ 2 =
        -((2 * (π : ℂ) * (m + 1 : ℂ)) ^ 2 - (x : ℂ) ^ 2) / 4 := by ring
    rw [he]
    field_simp
    all_goals ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [tsum_congr ht, tsum_div_const, tsum_neg]
  generalize hs : (∑' n : ℕ, 1 /
    (((x : ℂ) / 2) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2 * (π : ℂ) ^ 2)) = s at hc ⊢
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  simp only [𝒩, if_neg hx0]
  push_cast
  rw [hc]
  field_simp [hxC]
  all_goals ring

/-- The full multiplier coefficient series converges on the same interval. -/
theorem summable_multiplierCoeff_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun n : ℕ ↦ multiplierCoeff n * x ^ n) := by
  apply Summable.even_add_odd
  · simpa only [multiplierCoeff_even] using summable_multiplierEvenCoeff_power hx
  · simp only [multiplierCoeff_odd, zero_mul, summable_zero]

/-- The multiplier Taylor series is the pole sum. -/
theorem multiplierCoeff_power_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, multiplierCoeff n * x ^ n) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by
  have hs := summable_multiplierCoeff_power hx
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ multiplierCoeff n * x ^ n)
    (hs.comp_injective (i := fun k : ℕ ↦ 2 * k) (by intro i j h; dsimp at h; omega))
    (hs.comp_injective (i := fun k : ℕ ↦ 2 * k + 1) (by intro i j h; dsimp at h; omega))
  simpa only [multiplierCoeff_even, multiplierCoeff_odd, zero_mul, tsum_zero, add_zero,
    multiplierEvenCoeff_power_eq_partialFractions hx] using hsplit.symm

/-- The constant coefficient is `𝒩(0) = 1/12`. -/
theorem multiplierCoeff_zero : multiplierCoeff 0 = 1 / 12 := by
  have hz := hasSum_zeta_two.mul_left (2 / (2 * π) ^ 2)
  have hs : HasSum (fun m : ℕ ↦ 2 / (2 * π * (m : ℝ)) ^ 2) (1 / 12) := by
    convert hz using 1
    · funext m
      rw [mul_pow]
      ring
    · field_simp
      ring
  have ht := (hasSum_nat_add_iff
    (f := fun m : ℕ ↦ 2 / (2 * π * (m : ℝ)) ^ 2) 1).mpr (by simpa using hs)
  rw [show (0 : ℕ) = 2 * 0 by omega, multiplierCoeff_even]
  simpa only [multiplierEvenCoeff, Nat.mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
    one_div] using ht.tsum_eq

/-- Assuming DLMF 4.22.3, for `|x| < 2π`, the positive series sums to `𝒩(x)`: `𝒩(x) = ∑ₙ νₙ xⁿ`. -/
theorem multiplierCoeff_series_eq (dlmf_4_22_3 : DLMF_4_22_3)
    (x : ℝ) (hx : |x| < 2 * π) :
    (∑' n : ℕ, multiplierCoeff n * x ^ n) = 𝒩 x := by
  by_cases hx0 : x = 0
  · subst x
    rw [tsum_eq_single 0]
    · simp [𝒩, multiplierCoeff_zero]
    · intro n hn
      simp [zero_pow hn]
  · rw [multiplierCoeff_power_eq_partialFractions hx]
    exact ((𝒩_eq_partialFractions dlmf_4_22_3) hx0 hx).symm

end RoundedClocks
