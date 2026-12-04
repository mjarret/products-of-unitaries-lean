/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Examples.PrecessingSpinMatrix
public import RoundedClocks.Preliminaries.Basic

/-! # Example 5.2(i): the limit at width `π`

With `ω = π` and `T` odd, the proof of Example 5.2 sets `N = cos(θ/(2T)) X - sin(θ/(2T)) Z`,
`ρ = (π²T² + θ²)^{1/2}/2`, `M = (πTX - θZ)/(2ρ)`, and `ζ = ρ - πT/2`. Its display has five
lines:

1. `‖V(T) - U(T)‖ = ‖(-iN)^T - (-iM)^T e^{-iζM}‖`;
2. `= ‖N - M cos ζ + i sin ζ‖`;
3. `= (‖N - M cos ζ‖² + sin² ζ)^{1/2}`;
4. `T ‖N - M cos ζ‖ → (π-2)|θ|/(2π)` (`tendsto_axes_distance`), which is
   `c₀ (‖H'(0)‖ + ‖H'(1)‖)` as `‖H'‖ = π|θ|/2` (`hamiltonian_derivWithin_norm`);
5. `T ζ → θ²/(4π)` (`tendsto_mul_ζ`).

The file follows this order, except that line 5 precedes line 4, which uses it.
-/

@[expose] public section

noncomputable section
namespace RoundedClocks.PrecessingSpin

open Filter Topology Real
open NormedSpace (exp)
open Complex (I)
open scoped Matrix.Norms.L2Operator

/-- Mathlib's exponential lemmas use the matrices as a normed algebra over `ℚ`. -/
local instance poweredAxisNormedAlgebra : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
  .restrictScalars ℚ ℂ _

/-! ## The matrices `N` and `M` and the numbers `ρ` and `ζ` -/



/-- Example 5.2(i): `N = cos(θ/(2T)) X - sin(θ/(2T)) Z`. -/
def N (θ : ℝ) (T : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (θ / (2 * T)) • X - Real.sin (θ / (2 * T)) • Z

/-- Example 5.2(i): `ρ = (π²T² + θ²)^{1/2}/2`. -/
def ρ (θ : ℝ) (T : ℕ) : ℝ := Real.sqrt (Real.pi ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2

/-- Example 5.2(i): `M = (πTX - θZ)/(2ρ)`. -/
def M (θ : ℝ) (T : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * ρ θ T)⁻¹ • ((Real.pi * T) • X - θ • Z)

/-- Example 5.2(i): `ζ = ρ - πT/2`. -/
def ζ (θ : ℝ) (T : ℕ) : ℝ := ρ θ T - Real.pi * T / 2

/-- The unit combination of `X` and `Z` proportional to `aX - θZ` is `cos β X - sin β Z` with
`β = arctan(θ/a)`. -/
theorem normalized_axis_angle {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    (Real.sqrt (a ^ 2 + θ ^ 2))⁻¹ • (a • X - θ • Z) =
      Real.cos (Real.arctan (θ / a)) • X -
        Real.sin (Real.arctan (θ / a)) • Z := by
  have hr : Real.sqrt (1 + (θ / a) ^ 2) = Real.sqrt (a ^ 2 + θ ^ 2) / a := by
    rw [show 1 + (θ / a) ^ 2 = (a ^ 2 + θ ^ 2) / a ^ 2 by field_simp,
      Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq ha.le]
  rw [Real.cos_arctan, Real.sin_arctan, hr, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

/-- The axis of `M`: `M = cos β X - sin β Z` with `β = arctan(θ/(πT))`. -/
theorem M_eq_axis (θ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    M θ T = Real.cos (Real.arctan (θ / (Real.pi * T))) • X -
      Real.sin (Real.arctan (θ / (Real.pi * T))) • Z := by
  have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  unfold M ρ
  rw [show 2 * (Real.sqrt (Real.pi ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2) =
      Real.sqrt (Real.pi ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) by ring,
    show Real.pi ^ 2 * (T : ℝ) ^ 2 = (Real.pi * T) ^ 2 by ring]
  exact normalized_axis_angle (mul_pos Real.pi_pos ht) θ


/-! ## Lines 1, 2, and 3 of the display in (i) -/



/-- The frame `e^{-isθZ/2}` is unitary. -/
theorem frame_exp_mem_unitary (θ s : ℝ) :
    exp (s • (-(θ / 2 * I) • Z)) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp [star_smul, show star Z = Z from Z_isHermitian]





/-- An involution raised to an odd power is itself. -/
theorem odd_power_axis (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hAA : A * A = 1) (T : ℕ) (hT : Odd T) : A ^ T = A := by
  rw [pow_eq_pow_mod T (pow_two A ▸ hAA), Nat.odd_iff.mp hT, pow_one]

/-- Line 2 of the display in (i) uses `N^T = N` for odd `T`. -/
theorem N_odd_power (θ : ℝ) (T : ℕ) (hT : Odd T) : N θ T ^ T = N θ T := by
  unfold N
  apply odd_power_axis _ _ T hT
  rw [sub_eq_add_neg, ← neg_smul, xz_square, neg_sq,
    Real.cos_sq_add_sin_sq, one_smul]

/-- `M` is a Hermitian involution. -/
theorem M_involution (θ : ℝ) (T : ℕ) (hT : 1 ≤ T) :
    (M θ T).IsHermitian ∧ M θ T * M θ T = 1 := by
  rw [M_eq_axis θ hT, sub_eq_add_neg, ← neg_smul]
  refine ⟨xz_hermitian _ _, ?_⟩
  rw [xz_square, neg_sq, Real.cos_sq_add_sin_sq, one_smul]

/-- Line 2 of the display in (i) uses `M^T = M` for odd `T`. -/
theorem M_odd_power (θ : ℝ) (T : ℕ) (hT : 1 ≤ T) (hodd : Odd T) : M θ T ^ T = M θ T :=
  odd_power_axis _ (M_involution θ T hT).2 T hodd

/-- Line 1 of the display in (i) uses `e^{-iρM} = (-iM)^T e^{-iζM}`: for a Hermitian involution
`A`, `e^{-irA} = (-iA)^T e^{-i(r - πT/2)A}`, as `e^{-iπA/2} = -iA`. -/
theorem axis_exp_split (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hAA : A * A = 1) (r : ℝ) (T : ℕ) :
    exp ((-I * (r : ℂ)) • A) =
      ((-I) • A) ^ T * exp ((-I * ((r - Real.pi * T / 2 : ℝ) : ℂ)) • A) := by
  have hhalf : exp ((-I * ((Real.pi / 2 : ℝ) : ℂ)) • A) = (-I) • A := by
    rw [exp_involution A hA hAA, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, mul_one,
      zero_sub, neg_smul]
  have hsum : (-I * (r : ℂ)) • A =
      T • ((-I * ((Real.pi / 2 : ℝ) : ℂ)) • A) +
        (-I * ((r - Real.pi * T / 2 : ℝ) : ℂ)) • A := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [hsum, NormedSpace.exp_add_of_commute, NormedSpace.exp_nsmul, hhalf]
  exact (((Commute.refl A).smul_left _).smul_right _).smul_left T

/-- Line 2 of the display in (i) uses `M e^{-iζM} = M cos ζ - i sin ζ`: for a Hermitian
involution `A`, `A e^{-izA} = A cos z - i sin z`. -/
theorem axis_mul_exp (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hAA : A * A = 1) (z : ℝ) :
    A * exp ((-I * (z : ℂ)) • A) =
      (Real.cos z : ℂ) • A - (I * Real.sin z) • 1 := by
  rw [exp_involution A hA hAA, mul_sub, mul_smul_comm, mul_one,
    mul_smul_comm, hAA]




/-- Line 1 of the display in (i) uses `S = -iN` at `ω = π`, as `e^{-iπX/4} = (1 - iX)/√2`. -/
theorem S_eq_neg_I_smul_N (θ : ℝ) (T : ℕ) :
    exp (-((Real.pi : ℂ) / 4 * I) • X) * exp ((θ / (2 * T) * I) • Z) *
      exp (-((Real.pi : ℂ) / 4 * I) • X) = (-I) • N θ T := by
  have hquarter : -((Real.pi : ℂ) / 4 * I) =
      -I * ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  have hangle : (θ : ℂ) / (2 * T) * I = I * ((θ / (2 * T) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hquarter, hangle]
  exact half_turn_step (θ / (2 * T))


/-- Lines 1–3 of (i): remove the unitary frame, use the odd powers of `N` and `M`,
then `(A+is)†(A+is)=A²+s²` for the real Pauli combination `A=N-M cos ζ`. -/
theorem odd_error_formula (θ : ℝ) (T : ℕ) (hT : 1 ≤ T) (hodd : Odd T)
    (hU : evolution (hamiltonian π θ) T T = exp (-(θ / 2 * I) • Z) *
      exp ((-I / 2) • ((π * T) • X - θ • Z)))
    (hV : roundedEvolution (hamiltonian π θ) T T = exp (-(θ / 2 * I) • Z) *
      (exp (-(π / 4 * I) • X) * exp ((θ / (2 * T) * I) • Z) *
        exp (-(π / 4 * I) • X)) ^ T) :
    ‖roundedEvolution (hamiltonian π θ) T T - evolution (hamiltonian π θ) T T‖ =
      √(‖N θ T - (Real.cos (ζ θ T) : ℂ) • M θ T‖ ^ 2 + Real.sin (ζ θ T) ^ 2) := by
  calc
    _ = ‖((-I) • N θ T) ^ T - ((-I) • M θ T) ^ T *
        exp ((-I * (ζ θ T : ℂ)) • M θ T)‖ := by
      have ht : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
      have hρ : ρ θ T ≠ 0 := by unfold ρ; positivity
      -- `(πTX - θZ)/2 = ρM`.
      have hgen : (-I / 2) • ((Real.pi * T) • X - θ • Z) =
          (-I * (ρ θ T : ℂ)) • M θ T := by
        simp only [M, ← Complex.coe_smul, smul_smul]
        congr 1
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hρ]
      have hframe : exp (-(θ / 2 * I) • Z) ∈
          unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa only [one_smul] using frame_exp_mem_unitary θ 1
      have hstep := S_eq_neg_I_smul_N θ T
      have hM := M_involution θ T hT
      have hsplit : exp ((-I * (ρ θ T : ℂ)) • M θ T) =
          ((-I) • M θ T) ^ T * exp ((-I * (ζ θ T : ℂ)) • M θ T) :=
        axis_exp_split (M θ T) hM.1 hM.2 (ρ θ T) T
      change ‖roundedEvolution (hamiltonian π θ) T T - evolution (hamiltonian π θ) T T‖ = _
      rw [hV, hU, hstep, hgen, hsplit, ← mul_sub]
      exact CStarRing.norm_mem_unitary_mul _ hframe
    _ = ‖N θ T - (Real.cos (ζ θ T) : ℂ) • M θ T + (I * Real.sin (ζ θ T)) • 1‖ := by
      have hM := M_involution θ T hT
      have hExp := axis_mul_exp (M θ T) hM.1 hM.2 (ζ θ T)
      rw [smul_pow, smul_pow, N_odd_power θ T hodd, M_odd_power θ T hT hodd, smul_mul_assoc,
        ← smul_sub, hExp,
        norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
      congr 1
      module
    _ = _ := by
      let a := Real.cos (θ / (2 * T)) - Real.cos (ζ θ T) * (2 * ρ θ T)⁻¹ * (Real.pi * T)
      let b := -Real.sin (θ / (2 * T)) + Real.cos (ζ θ T) * (2 * ρ θ T)⁻¹ * θ
      have hA : N θ T - (Real.cos (ζ θ T) : ℂ) • M θ T = a • X + b • Z := by
        simp only [N, M, a, b, Complex.coe_smul]
        module
      rw [hA]
      exact xz_imaginary_norm a b (Real.sin (ζ θ T))

/-! ## Line 5 of the display in (i): `T ζ → θ²/(4π)` -/



/-- If `x_n → 0`, `n x_n → a`, and `f'(0) = b`, then `n(f(x_n)-f(0)) → ab`. -/
theorem scaled_derivative_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b : E} {a : ℝ} {x : ℕ → ℝ}
    (hf : HasDerivAt f b 0) (hx : Tendsto x atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • (f (x n) - f 0)) atTop (𝓝 (a • b)) := by
  simpa using hf.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ)
    (c := fun n : ℕ ↦ (n : ℝ)) hx (Eventually.of_forall fun _ ↦ Set.mem_univ _) ha

/-- `ζ = θ²/(2(2ρ + πT))`, multiplied by `T`: for `a > 0` and `t > 0`,
`t((a²t² + θ²)^{1/2}/2 - at/2) = θ²/(2((a² + (θ/t)²)^{1/2} + a))`. With `a = π` and `t = T` the left
side is `Tζ`. -/
theorem phase_defect_rationalized {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    t * (Real.sqrt (a ^ 2 * t ^ 2 + θ ^ 2) / 2 - a * t / 2) =
      θ ^ 2 / (2 * (Real.sqrt (a ^ 2 + (θ / t) ^ 2) + a)) := by
  have hinside : a ^ 2 * t ^ 2 + θ ^ 2 = t ^ 2 * (a ^ 2 + (θ / t) ^ 2) := by
    field_simp
  have hroot : Real.sqrt (a ^ 2 * t ^ 2 + θ ^ 2) =
      t * Real.sqrt (a ^ 2 + (θ / t) ^ 2) := by
    rw [hinside, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have hden : Real.sqrt (a ^ 2 + (θ / t) ^ 2) + a ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha)
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg (θ / t)))
  rw [hroot]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hden)).mpr
  calc
    t * (t * Real.sqrt (a ^ 2 + (θ / t) ^ 2) / 2 - a * t / 2) *
        (2 * (Real.sqrt (a ^ 2 + (θ / t) ^ 2) + a)) =
        t ^ 2 * ((Real.sqrt (a ^ 2 + (θ / t) ^ 2)) ^ 2 - a ^ 2) := by ring
    _ = θ ^ 2 := by rw [hs]; field_simp; ring

/-- `T((a²T² + θ²)^{1/2}/2 - aT/2) → θ²/(4a)` as `T → ∞`. Part (i) uses `a = π` and part (ii) uses
`a = 2π`. -/
theorem phase_defect_limit {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
      (Real.sqrt (a ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - a * T / 2))
      atTop (𝓝 (θ ^ 2 / (4 * a))) := by
  have hzero := tendsto_const_div_atTop_nhds_zero_nat θ
  have hroot : Tendsto (fun T : ℕ ↦ Real.sqrt (a ^ 2 + (θ / (T : ℝ)) ^ 2))
      atTop (𝓝 a) := by
    have hs := ((tendsto_const_nhds (x := a ^ 2)).add (hzero.pow 2)).sqrt
    norm_num only [zero_pow, add_zero] at hs
    rwa [Real.sqrt_sq ha.le] at hs
  have hlim := (tendsto_const_nhds (x := θ ^ 2)).div ((hroot.add_const a).const_mul 2)
    (by positivity : 2 * (a + a) ≠ 0)
  rw [show 2 * (a + a) = 4 * a by ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (phase_defect_rationalized ha (by exact_mod_cast hT) θ).symm

/-- `(a²T² + θ²)^{1/2}/2 - aT/2 → 0` as `T → ∞`. -/
theorem phase_defect_tendsto_zero {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ Real.sqrt (a ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - a * T / 2)
      atTop (𝓝 0) := by
  have hp := (phase_defect_limit ha θ).mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  simp only [mul_zero] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  field_simp

/-- Line 5 of the display in (i): `T ζ → θ²/(4π)`, as `ζ = θ²/(2(2ρ + πT))`. -/
theorem tendsto_mul_ζ (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ζ θ T) atTop (𝓝 (θ ^ 2 / (4 * π))) :=
  phase_defect_limit pi_pos θ

/-- `ζ → 0` as `T → ∞`. -/
theorem tendsto_ζ (θ : ℝ) : Tendsto (fun T : ℕ ↦ ζ θ T) atTop (𝓝 0) :=
  phase_defect_tendsto_zero pi_pos θ

/-- `n (a/n) → a`. -/
theorem scaled_div_limit (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (a / n)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp


/-! ## Line 4 of the display in (i): `T ‖N - M cos ζ‖ → (π-2)|θ|/(2π)` -/



/-- `‖Z‖ = 1`. -/
theorem norm_Z : ‖Z‖ = 1 := by
  exact CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff.mpr
    (by rw [show star Z = Z from Z_isHermitian]; exact Z_mul_Z))

/-- If `x_n → 0` and `n x_n → a`, then `n sin(x_n) → a`. -/
theorem scaled_sin_limit {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.sin (x n)) atTop (𝓝 a) := by
  simpa only [smul_eq_mul, Real.sin_zero, Real.cos_zero, sub_zero, mul_one] using
    scaled_derivative_limit (Real.hasDerivAt_sin 0) hx ha

/-- The rationalized phase defect at reciprocal time `x = 1/T`. -/
def phase (a θ x : ℝ) : ℝ :=
  θ ^ 2 * x / (2 * (Real.sqrt (a ^ 2 + (θ * x) ^ 2) + a))

/-- The phase defect equals its rationalized expression at `x = 1/T`. -/
theorem phase_nat {a : ℝ} (ha : 0 < a) (θ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    Real.sqrt (a ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - a * T / 2 =
      phase a θ (1 / T) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have h := phase_defect_rationalized ha ht θ
  apply mul_left_cancel₀ (ne_of_gt ht)
  rw [h]
  dsimp [phase]
  field_simp

/-- The unit axis `cos t X - sin t Z`. -/
def axis (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Real.cos t • X - Real.sin t • Z

/-- The tangent to the unit axis at zero is `-Z`. -/
theorem axis_hasDerivAt : HasDerivAt axis (-Z) 0 := by
  simpa [axis] using ((Real.hasDerivAt_cos 0).smul_const X).sub
    ((Real.hasDerivAt_sin 0).smul_const Z)

/-- The axes make the angle `θx/2-arctan(θx/π)`; their first variation is `(θ/π-θ/2)Z`. -/
theorem axes_hasDerivAt (θ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ axis (θ / 2 * x) - Real.cos (phase π θ x) •
        axis (Real.arctan (θ / π * x))) ((θ / π - θ / 2) • Z) 0 := by
  have hp : DifferentiableAt ℝ (phase π θ) 0 := by
    unfold phase
    fun_prop (disch := positivity)
  have hc : HasDerivAt (fun x ↦ Real.cos (phase π θ x)) 0 0 := by
    simpa [phase] using (Real.hasDerivAt_cos (phase π θ 0)).comp 0 hp.hasDerivAt
  have hs (c : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hα := axis_hasDerivAt.scomp_of_eq 0 (hs (θ / 2)) (by simp)
  have hβ := axis_hasDerivAt.scomp_of_eq 0
    ((Real.hasDerivAt_arctan 0).comp_of_eq 0 (hs (θ / π)) (by simp)) (by simp)
  convert hα.sub (hc.smul hβ) using 1
  simp [phase, axis]
  module

/-- Line 4 of (i): `T ‖N-M cos ζ‖ → (π-2)|θ|/(2π)`, by the angle between the axes. -/
theorem tendsto_axes_distance (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖N θ T - (Real.cos (ζ θ T) : ℂ) • M θ T‖)
      atTop (𝓝 ((π - 2) * |θ| / (2 * π))) := by
  have h := (scaled_derivative_limit (axes_hasDerivAt θ)
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) (scaled_div_limit 1)).norm
  have he : |θ / π - θ / 2| = (π - 2) * |θ| / (2 * π) := by
    rw [show θ / π - θ / 2 = -((π - 2) * θ / (2 * π)) by field_simp; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos (by linarith [pi_gt_three] : 0 < π - 2),
      abs_of_pos (by positivity : 0 < 2 * π)]
  simp only [one_smul, norm_smul, Real.norm_eq_abs, norm_Z, mul_one, he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [M_eq_axis θ hT, show ζ θ T = phase π θ (1 / T) from phase_nat pi_pos θ hT]
  have hp0 : phase π θ 0 = 0 := by simp [phase]
  simp only [mul_zero, hp0, Real.cos_zero, Real.arctan_zero, one_smul, sub_self,
    sub_zero, Complex.coe_smul, abs_of_nonneg (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  rw [show θ / 2 * (1 / T) = θ / (2 * T) by ring,
    show θ / π * (1 / T) = θ / (π * T) by ring]
  rfl





/-- Line 4 of the display in (i) uses `‖H'‖ = π|θ|/2`: for `ω ≥ 0`, `‖H'(s)‖ = ω|θ|/2` for
`s ∈ [0,1]`, one-sided at `0` and `1`. -/
theorem hamiltonian_derivWithin_norm {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let H := fun t : ℝ ↦ (ω / 2 : ℝ) •
      (exp (-(θ * t / 2 * I) • Z) * X * exp ((θ * t / 2 * I) • Z))
    ‖derivWithin H (Set.Icc (0 : ℝ) 1) s‖ = ω * |θ| / 2 := by
  intro H
  have hH : H = fun t : ℝ ↦ (ω / 2) •
      (Real.cos (θ * t) • X + Real.sin (θ * t) • Y) :=
    funext (hamiltonian_eq_axis ω θ)
  let A := -Real.sin (θ * s) • X + Real.cos (θ * s) • Y
  have hd : HasDerivAt H ((ω * θ / 2) • A) s := by
    rw [hH]
    have ht := (hasDerivAt_id s).const_mul θ
    convert (((Real.hasDerivAt_cos (θ * s)).comp s ht).smul_const X |>.add
      (((Real.hasDerivAt_sin (θ * s)).comp s ht).smul_const Y)).const_smul
        (ω / 2 : ℝ) using 1
    dsimp [A]
    module
  have hunit := xy_unitary (-Real.sin (θ * s)) (Real.cos (θ * s))
    (by rw [neg_sq, Real.sin_sq_add_cos_sq])
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), norm_smul,
    CStarRing.norm_of_mem_unitary hunit, mul_one, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hω, abs_of_pos (by norm_num : (0 : ℝ) < 2)]


/-! ## The limit in (i) -/



/-- Together, lines 3, 4, and 5 give (i):
`(((π-2)|θ|/(2π))² + (θ²/(4π))²)^{1/2} = c₀ · π|θ| · (1 + θ²/(4(π-2)²))^{1/2}` with
`c₀ = 1/(2π) - 1/π²`. -/
theorem odd_limit_factored (θ : ℝ) :
    Real.sqrt (((π - 2) * |θ| / (2 * π)) ^ 2 + (θ ^ 2 / (4 * π)) ^ 2) =
      (1 / (2 * π) - 1 / π ^ 2) * (π * |θ|) *
        Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2)) := by
  have hp : 0 < π - 2 := by linarith [pi_gt_three]
  have hc : (1 / (2 * π) - 1 / π ^ 2) * (π * |θ|) =
      (π - 2) * |θ| / (2 * π) := by field_simp
  rw [hc]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  simp only [div_pow, mul_pow, sq_abs]
  field_simp
  ring


end RoundedClocks.PrecessingSpin
