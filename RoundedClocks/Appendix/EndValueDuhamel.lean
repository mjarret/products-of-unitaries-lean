/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocks.Appendix.ExponentialDuhamel
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Lemma A.3: the matrices `X` and `Λ`

With `Ω'_σ = e^{iσΩ} Ω' e^{-iσΩ}`, the proof of Lemma A.3 sets `X = ∫_{-1/2}^{1/2} Ω'_τ dτ` and
`Λ = -i∫_{-1/2}^{1/2} ∫₀^τ Ω'_σ dσ dτ`. Then `Ω' = X + [Ω,Λ]`, `‖X‖ = ‖(e^{-iΩ})'‖`, and
`‖Λ‖ ≤ ‖Ω'‖/4`. Here `evol Ω σ` is `e^{-iσΩ}`, `centeredDuhamel Ω D` is `X`, and
`centeredRemainder Ω D` is `Λ`, with `D` in place of `Ω'`.
-/
@[expose] public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open RoundedClocks.EndValue
namespace RoundedClocks.EndValue
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The `X = ∫_{-1/2}^{1/2} Ω'_τ dτ` of the proof of Lemma A.3, with `Ω'_τ = e^{iτΩ} Ω' e^{-iτΩ}`;
here `Θ` is `Ω` and `Ωd` is `Ω'`. -/
def centeredDuhamel (Θ Ωd : 𝕄) : 𝕄 :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evol Θ (-τ) * Ωd * evol Θ τ

/-- Duhamel's formula in the paper's form: `(e^{-iΩ})' = -i∫₀¹ e^{-iσΩ} Ω' e^{-i(1-σ)Ω} dσ`. -/
theorem centered_evolDeriv_duhamel [NeZero d] (Θ Ωd : 𝕄) :
    evolDeriv Θ Ωd = -I • ∫ σ in (0 : ℝ)..1,
      evol Θ σ * Ωd * evol Θ (1 - σ) := by
  rw [evolDeriv_apply]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun σ : ℝ ↦ evol Θ σ * Ωd * evol Θ (1 - σ)) 1
    (a := 0) (b := 1)
  simpa only [sub_self, sub_zero, sub_sub_cancel] using h

/-- `(e^{-iΩ})' = -i e^{-iΩ/2} X e^{-iΩ/2}`, by the substitution `σ = 1/2 - τ`; stated as
`X = i e^{iΩ/2} (e^{-iΩ})' e^{iΩ/2}`. -/
theorem centeredDuhamel_eq_conjugated_deriv [NeZero d] (Θ Ωd : 𝕄) :
    centeredDuhamel Θ Ωd =
      I • (evol Θ (-1 / 2) * evolDeriv Θ Ωd * evol Θ (-1 / 2)) := by
  let F : ℝ → 𝕄 := fun σ ↦ evol Θ σ * Ωd * evol Θ (1 - σ)
  let L := ContinuousLinearMap.mulLeftRight ℂ 𝕄 (evol Θ (-1 / 2))
    (evol Θ (-1 / 2))
  have hF : Continuous F := ((continuous_evol Θ).mul continuous_const).mul
    ((continuous_evol Θ).comp (continuous_const.sub continuous_id))
  have hL (σ : ℝ) : L (F σ) =
      evol Θ (-(1 / 2 - σ)) * Ωd * evol Θ (1 / 2 - σ) := by
    change evol Θ (-1 / 2) * (evol Θ σ * Ωd * evol Θ (1 - σ)) *
      evol Θ (-1 / 2) = _
    calc
      _ = (evol Θ (-1 / 2) * evol Θ σ) * Ωd *
          (evol Θ (1 - σ) * evol Θ (-1 / 2)) := by simp only [mul_assoc]
      _ = _ := by
        rw [← evol_add, ← evol_add,
          show -1 / 2 + σ = -(1 / 2 - σ) by ring,
          show (1 - σ) + -1 / 2 = 1 / 2 - σ by ring]
  have hphase : I * -I = (1 : ℂ) := by simp
  rw [centered_evolDeriv_duhamel, mul_smul_comm, smul_mul_assoc,
    smul_smul, hphase, one_smul]
  change centeredDuhamel Θ Ωd = L (∫ σ in (0 : ℝ)..1, F σ)
  rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)]
  simp_rw [hL]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ evol Θ (-τ) * Ωd * evol Θ τ) (1 / 2) (a := 0) (b := 1)
  norm_num at hsub
  simpa only [centeredDuhamel, neg_div, neg_sub] using hsub.symm

/-- `‖X‖ = ‖(e^{-iΩ})'‖`. -/
theorem norm_centeredDuhamel [NeZero d] {Θ : 𝕄} (hΘ : Θ.IsHermitian) (Ωd : 𝕄) :
    ‖centeredDuhamel Θ Ωd‖ = ‖evolDeriv Θ Ωd‖ := by
  have hmem (u : ℝ) : evol Θ u ∈ unitary 𝕄 := by
    simpa only [evol, frozenEvolution, Complex.coe_smul] using
      exp_neg_I_smul_isUnitary hΘ u
  rw [centeredDuhamel_eq_conjugated_deriv, norm_smul, Complex.norm_I, one_mul,
    norm_unitary_mul_mul _ (hmem _) (hmem _)]

/-- The inner integral `∫₀^τ Ω'_σ dσ` in the definition of `Λ`. -/
def centeredPrimitive (Ω D : 𝕄) (τ : ℝ) : 𝕄 :=
  ∫ σ in (0 : ℝ)..τ, evol Ω (-σ) * D * evol Ω σ

/-- The `Λ = -i∫_{-1/2}^{1/2} ∫₀^τ Ω'_σ dσ dτ` of the proof of Lemma A.3. -/
def centeredRemainder (Ω D : 𝕄) : 𝕄 :=
  -I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), centeredPrimitive Ω D τ

/-- `σ ↦ Ω'_σ` is continuous. -/
theorem continuous_centeredConjugation (Ω D : 𝕄) :
    Continuous (fun τ : ℝ ↦ evol Ω (-τ) * D * evol Ω τ) :=
  (((continuous_evol Ω).comp continuous_neg).mul continuous_const).mul (continuous_evol Ω)

/-- `τ ↦ ∫₀^τ Ω'_σ dσ` is continuous. -/
theorem continuous_centeredPrimitive (Ω D : 𝕄) : Continuous (centeredPrimitive Ω D) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_centeredConjugation Ω D).intervalIntegrable a b) 0

/-- `∂_σ Ω'_σ = i[Ω, Ω'_σ]`. -/
theorem centered_conjugation_hasDerivAt (Ω D : 𝕄) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t)
      (I • adL Ω (evol Ω (-σ) * D * evol Ω σ)) σ := by
  let f : ℝ → 𝕄 := fun t ↦ evol Ω (-t) * D * evol Ω t
  have hcomm (t : ℝ) : Ω * evol Ω t = evol Ω t * Ω :=
    ((((Commute.refl Ω).smul_right (-I)).smul_right t).exp_right).eq
  change HasDerivAt f (I • adL Ω (f σ)) σ
  have hn : HasDerivAt (fun s : ℝ ↦ evol Ω (-s))
      (I • (Ω * evol Ω (-σ))) σ := by
    simpa only [smul_mul_assoc, neg_smul, neg_neg, one_smul, neg_mul] using
      (hasDerivAt_evol Ω (-σ)).scomp σ (hasDerivAt_neg σ)
  convert (hn.mul_const D).mul (hasDerivAt_evol Ω σ) using 1
  simp only [f, adL_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
    neg_smul, neg_mul, mul_neg, mul_assoc]
  rw [hcomm σ]
  module

/-- `[Ω, Ω'_σ] = -i ∂_σ Ω'_σ`. -/
theorem centered_conjugation_commutator_eq_deriv (Ω D : 𝕄) (σ : ℝ) :
    adL Ω (evol Ω (-σ) * D * evol Ω σ) =
      -I • deriv (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t) σ := by
  rw [(centered_conjugation_hasDerivAt Ω D σ).deriv, smul_smul]
  simp

/-- The four lines of `[Ω,Λ] = Ω' - X`: commute `adL Ω` through the two integrals,
use `[Ω,Ω'_σ] = -i ∂_σ Ω'_σ`, integrate the derivative, and subtract `X`. -/
theorem centeredDuhamel_decomposition (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) = D - centeredDuhamel Ω D := by
  let f : ℝ → 𝕄 := fun σ ↦ evol Ω (-σ) * D * evol Ω σ
  have hc : Continuous f := continuous_centeredConjugation Ω D
  calc
    _ = -I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, adL Ω (f σ) := by
      rw [centeredRemainder, map_smul,
        ← (adL Ω).intervalIntegral_comp_comm
          ((continuous_centeredPrimitive Ω D).intervalIntegrable _ _)]
      congr 1
      exact intervalIntegral.integral_congr fun τ _ ↦
        ((adL Ω).intervalIntegral_comp_comm (hc.intervalIntegrable 0 τ)).symm
    _ = -(∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, deriv f σ) := by
      simp_rw [f, centered_conjugation_commutator_eq_deriv, intervalIntegral.integral_smul]
      simp only [smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]
    _ = -(∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f τ - D) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro τ _
      have hd := centered_conjugation_hasDerivAt Ω D
      simp_rw [show ∀ σ, deriv f σ = I • adL Ω (f σ) from fun σ ↦ (hd σ).deriv]
      simpa only [f, neg_zero, evol_zero, one_mul, mul_one] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hd σ)
          (((adL Ω).continuous.comp hc).const_smul I |>.intervalIntegrable 0 τ)
    _ = _ := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num only [show (1 / 2 : ℝ) - -1 / 2 = 1 by norm_num, one_smul]
      simp only [f, centeredDuhamel, neg_div, neg_sub]

/-- `Ω' = X + [Ω,Λ]`. -/
theorem centeredDuhamel_add_commutator (Ω D : 𝕄) :
    D = centeredDuhamel Ω D + adL Ω (centeredRemainder Ω D) := by
  rw [centeredDuhamel_decomposition Ω D]
  abel

/-- `‖∫₀^τ Ω'_σ dσ‖ ≤ |τ| ‖Ω'‖`, as conjugation by a unitary preserves the norm. -/
theorem norm_centeredPrimitive_le {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) :
    ‖centeredPrimitive Ω D τ‖ ≤ |τ| * ‖D‖ := by
  have hmem (u : ℝ) : evol Ω u ∈ unitary 𝕄 := by
    simpa only [evol, frozenEvolution, Complex.coe_smul] using
      exp_neg_I_smul_isUnitary hΩ u
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
    (f := fun σ : ℝ ↦ evol Ω (-σ) * D * evol Ω σ) (C := ‖D‖) (fun σ _ ↦ by
      rw [norm_unitary_mul_mul _ (hmem _) (hmem _)])
  simpa only [centeredPrimitive, sub_zero, mul_comm] using hb

/-- `∫_{-1/2}^{1/2} |τ| dτ = 1/4`. -/
theorem integral_abs_centered_half :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |τ|) = 1 / 4 := by
  have hreflect := intervalIntegral.integral_comp_neg (fun τ : ℝ ↦ |τ|)
    (a := -1 / 2) (b := 0)
  simp only [abs_neg, neg_zero, neg_div, neg_neg] at hreflect
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-1 / 2) 0)
    (continuous_abs.intervalIntegrable 0 (1 / 2)), neg_div, hreflect]
  rw [intervalIntegral.integral_congr (fun τ hτ ↦ abs_of_nonneg
    (show 0 ≤ τ from (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hτ).1)), integral_id]
  norm_num

/-- `‖Λ‖ ≤ ∫_{-1/2}^{1/2} |τ| dτ ‖Ω'‖ = ‖Ω'‖/4`. -/
theorem norm_centeredRemainder_le {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) :
    ‖centeredRemainder Ω D‖ ≤ ‖D‖ / 4 := by
  rw [centeredRemainder, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (Filter.Eventually.of_forall fun τ _ ↦ norm_centeredPrimitive_le hΩ D τ)
    ((continuous_abs.mul continuous_const).intervalIntegrable _ _)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_abs_centered_half]
  ring

end RoundedClocks.EndValue
