/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Definitions

/-! # Example 5.2: the Pauli matrices `X` and `Z`

The matrix identities used in the proof of Example 5.2: the relations of `X` and `Z`,
`e^{-iaA} = cos a - i sin a A` for a Hermitian involution `A`, the step `S = -iN` at `ω = π`, and
`‖A + is‖² = ‖A‖² + s²` for a real combination `A` of `X` and `Z` and real `s`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix
open NormedSpace (exp)

noncomputable section
namespace RoundedClocks.PrecessingSpin

attribute [local instance] matrixCStarAlgebra

/-- The Pauli matrix `X`. -/
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z = diag(1, -1)`. -/
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli matrix `Y = -iZX`. -/
def Y : Matrix (Fin 2) (Fin 2) ℂ := -Complex.I • (Z * X)

/-- The spin Hamiltonian `H(s) = (ω/2)e^{-iθsZ/2}Xe^{iθsZ/2}`. -/
def hamiltonian (ω θ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ω / 2 : ℝ) • (exp (-(θ * s / 2 * Complex.I) • Z) * X *
    exp ((θ * s / 2 * Complex.I) • Z))

/-- The relations of the Pauli matrices `X` and `Z`, checked entry by entry. -/
private theorem pauli_relations :
    X.IsHermitian ∧ Z.IsHermitian ∧ X * X = 1 ∧ Z * Z = 1 ∧ X * Z + Z * X = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [X, Z, Matrix.IsHermitian, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- `X` is Hermitian. -/
theorem X_isHermitian : X.IsHermitian := pauli_relations.1

/-- `Z` is Hermitian. -/
theorem Z_isHermitian : Z.IsHermitian := pauli_relations.2.1

/-- `X² = 1`. -/
theorem X_mul_X : X * X = 1 := pauli_relations.2.2.1

/-- `Z² = 1`. -/
theorem Z_mul_Z : Z * Z = 1 := pauli_relations.2.2.2.1

/-- `X` and `Z` anticommute: `XZ + ZX = 0`. -/
theorem X_mul_Z_add_Z_mul_X : X * Z + Z * X = 0 := pauli_relations.2.2.2.2

/-- `Y` is a Hermitian involution and anticommutes with `X` and `Z`. -/
theorem Y_relations : Y.IsHermitian ∧ Y * Y = 1 ∧ X * Y + Y * X = 0 ∧
    Z * Y + Y * Z = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Y, X, Z, Matrix.IsHermitian, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- For a Hermitian involution `A`, `e^{-iaA} = cos a - i sin a A`, by the functional calculus on
the spectrum `{1, -1}`. -/
theorem exp_involution (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hAA : A * A = 1) (a : ℝ) :
    exp ((-Complex.I * (a : ℂ)) • A) =
      (Real.cos a : ℂ) • 1 - (Complex.I * Real.sin a) • A := by
  have hnormal : IsStarNormal A := hA.isSelfAdjoint.isStarNormal
  have hspectrum (z : ℂ) (hz : z ∈ spectrum ℂ A) : z = 1 ∨ z = -1 := by
    have hs := spectrum.pow_mem_pow A 2 hz
    rw [pow_two, hAA, spectrum.one_eq, Set.mem_singleton_iff] at hs
    exact sq_eq_one_iff.mp hs
  rw [← CFC.complex_exp_eq_normedSpace_exp,
    ← cfc_comp_const_mul (-Complex.I * a) Complex.exp A
      Complex.continuous_exp.continuousOn]
  calc
    _ = cfc (fun z : ℂ ↦ (Real.cos a : ℂ) - (Complex.I * Real.sin a) * z) A := by
      apply cfc_congr
      intro z hz
      rcases hspectrum z hz with rfl | rfl
      · dsimp only
        rw [mul_one, show -Complex.I * (a : ℂ) = (-a : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]
        simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        ring
      · dsimp only
        rw [show (-Complex.I * (a : ℂ)) * (-1) = (a : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
    _ = _ := by
      rw [cfc_sub (fun _ : ℂ ↦ (Real.cos a : ℂ))
        (fun z : ℂ ↦ (Complex.I * Real.sin a) * z) A continuousOn_const
        (continuous_const.mul continuous_id).continuousOn,
        cfc_const _ A hnormal, cfc_const_mul_id _ A hnormal,
        Algebra.algebraMap_eq_smul_one]

/-- Conjugation by the `Z` rotation sends `X` to `cos(2a)X + sin(2a)Y`. -/
theorem conjugate_X (a : ℝ) :
    exp ((-Complex.I * (a : ℂ)) • Z) * X * exp ((Complex.I * (a : ℂ)) • Z) =
      Real.cos (2 * a) • X + Real.sin (2 * a) • Y := by
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_left X_mul_Z_add_Z_mul_X
  have hZXZ : Z * X * Z = -X := by rw [mul_assoc, hXZ, mul_neg, ← mul_assoc, Z_mul_Z, one_mul]
  rw [show Complex.I * (a : ℂ) = -Complex.I * ((-a : ℝ) : ℂ) by push_cast; ring,
    exp_involution Z Z_isHermitian Z_mul_Z, exp_involution Z Z_isHermitian Z_mul_Z,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hZXZ, hXZ]
  simp only [Y, ← Complex.coe_smul]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]
  ring

/-- `e^{-iπX/4} = (1 - iX)/√2`. -/
theorem quarter_turn_X :
    exp ((-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • X) =
      (Real.sqrt 2)⁻¹ • (1 - Complex.I • X) := by
  rw [exp_involution X X_isHermitian X_mul_X,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := Real.sqrt_div_self
  rw [hs]
  match_scalars <;> simp [mul_comm]

/-- At `ω = π`, `S = -iN`: `e^{-iπX/4} e^{iεZ} e^{-iπX/4} = -i(cos ε X - sin ε Z)`, as
`e^{-iπX/4} = (1 - iX)/√2`. -/
theorem half_turn_step (epsilon : ℝ) :
    let E := exp ((-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • X)
    E * exp ((Complex.I * (epsilon : ℂ)) • Z) * E =
      (-Complex.I) • (Real.cos epsilon • X - Real.sin epsilon • Z) := by
  dsimp only
  rw [quarter_turn_X,
    show Complex.I * (epsilon : ℂ) = -Complex.I * ((-epsilon : ℝ) : ℂ) by push_cast; ring,
    exp_involution Z Z_isHermitian Z_mul_Z, Real.cos_neg, Real.sin_neg]
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_left X_mul_Z_add_Z_mul_X
  have hXZX : X * Z * X = -Z := by rw [hXZ, neg_mul, mul_assoc, X_mul_X, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hr]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [X_mul_X, hXZX, hXZ]
  simp only [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
  simp only [← Complex.coe_smul]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  ring

/-- A real combination `aX + bZ` is Hermitian. -/
theorem xz_hermitian (a b : ℝ) : (a • X + b • Z).IsHermitian := by
  exact ((show IsSelfAdjoint a from rfl).smul X_isHermitian.isSelfAdjoint).add
    ((show IsSelfAdjoint b from rfl).smul Z_isHermitian.isSelfAdjoint)

/-- A real combination of anticommuting involutions squares to `a²+b²`. -/
theorem pauli_square (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B + B * A = 0) (a b : ℝ) :
    (a • A + b • B) * (a • A + b • B) = (a ^ 2 + b ^ 2) • 1 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [hA, hB, eq_neg_of_add_eq_zero_left hAB]
  module

/-- `(aX + bZ)² = a²+b²`. -/
theorem xz_square (a b : ℝ) :
    (a • X + b • Z) * (a • X + b • Z) = (a ^ 2 + b ^ 2) • 1 :=
  pauli_square X Z X_mul_X Z_mul_Z X_mul_Z_add_Z_mul_X a b

/-- The spin Hamiltonian is `(ω/2)(cos(θs)X + sin(θs)Y)`. -/
theorem hamiltonian_eq_axis (ω θ s : ℝ) :
    hamiltonian ω θ s = (ω / 2) • (Real.cos (θ * s) • X + Real.sin (θ * s) • Y) := by
  unfold hamiltonian
  have h := conjugate_X (θ * s / 2)
  convert congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ (ω / 2 : ℝ) • A) h using 2 <;>
    congr 1 <;> push_cast <;> ring

/-- Every unit real combination of `X` and `Y` is unitary. -/
theorem xy_unitary (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    a • X + b • Y ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA : (a • X + b • Y).IsHermitian :=
    ((IsSelfAdjoint.all _).smul X_isHermitian.isSelfAdjoint).add
      ((IsSelfAdjoint.all _).smul Y_relations.1.isSelfAdjoint)
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [show star (a • X + b • Y) = a • X + b • Y from hA,
    pauli_square X Y X_mul_X Y_relations.2.1 Y_relations.2.2.1, hab, one_smul]

/-- `A² = ‖A‖²` for a real combination `A = aX + bZ`. -/
theorem xz_square_norm (a b : ℝ) :
    (a • X + b • Z) * (a • X + b • Z) = ‖a • X + b • Z‖ ^ 2 • 1 := by
  have hnorm := congrArg norm (xz_square a b)
  rw [(xz_hermitian a b).isSelfAdjoint.norm_mul_self, norm_smul, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
  rw [hnorm, xz_square]

/-- `(A + is)†(A + is) = A² + s²` for Hermitian `A` and real `s`. -/
theorem imaginary_square (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (s : ℝ) :
    (A + (Complex.I * s) • 1)† * (A + (Complex.I * s) • 1) =
      A * A + (s ^ 2 : ℝ) • 1 := by
  have ha : star A = A := hA
  change star (A + (Complex.I * s) • 1) * (A + (Complex.I * s) • 1) = _
  simp only [star_add, star_smul, star_one, ha, Complex.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- Line 3 of the display in (i) uses `‖A + is‖ = (‖A‖² + s²)^{1/2}` for a real combination
`A = aX + bZ` and real `s`. -/
theorem xz_imaginary_norm (a b s : ℝ) :
    let A := a • X + b • Z
    ‖A + (Complex.I * (s : ℂ)) • 1‖ = Real.sqrt (‖A‖ ^ 2 + s ^ 2) := by
  dsimp only
  have hnorm := congrArg norm (imaginary_square _ (xz_hermitian a b) s)
  change ‖star (a • X + b • Z + (Complex.I * s) • 1) *
    (a • X + b • Z + (Complex.I * s) • 1)‖ =
      ‖(a • X + b • Z) * (a • X + b • Z) + (s ^ 2 : ℝ) • 1‖ at hnorm
  rw [xz_square_norm, ← add_smul, CStarRing.norm_star_mul_self,
    norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hnorm
  rw [← hnorm, ← pow_two, Real.sqrt_sq (norm_nonneg _)]

end RoundedClocks.PrecessingSpin
