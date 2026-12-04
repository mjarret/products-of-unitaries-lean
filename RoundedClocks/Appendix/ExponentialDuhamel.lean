/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Appendix.JacobiTelescope
public import RoundedClocks.Preliminaries.PiecewiseEvolution

/-! # Lemma A.3: Duhamel's formula for `(e^{-iΩ})'`

The proof of Lemma A.3 uses Duhamel's formula
`(e^{-iΩ})' = -i∫₀¹ e^{-iσΩ} Ω' e^{-i(1-σ)Ω} dσ` by Bhatia,
Example X.4.2(v), and the chain rule. The map
`X ↦ e^{-iX}` has derivative
`E ↦ -i∫₀¹ e^{-i(1-u)X₀} E e^{-iuX₀} du`. Here `evol G u` is `e^{-iuG}` and `evolDeriv X₀` is that
derivative.
-/

@[expose] public section
noncomputable section
open NormedSpace Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
namespace RoundedClocks.EndValue
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `evol G u` is `e^{-iuG}`. -/
abbrev evol (G : 𝕄) (u : ℝ) : 𝕄 := frozenEvolution G u

/-- `e^{-i0G} = 1`. -/
theorem evol_zero (G : 𝕄) : evol G 0 = 1 := by simp [evol, frozenEvolution]

/-- `e^{-i(u+v)G} = e^{-iuG} e^{-ivG}`. -/
theorem evol_add (G : 𝕄) (u v : ℝ) : evol G (u + v) = evol G u * evol G v := by
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  rw [evol, frozenEvolution, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

/-- `(e^{-iuG})' = -iG e^{-iuG}`, the derivative in `u`. -/
theorem hasDerivAt_evol (G : 𝕄) (u : ℝ) :
    HasDerivAt (evol G) ((-I • G) * evol G u) u :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) _ _

/-- `u ↦ e^{-iuG}` is continuous. -/
theorem continuous_evol (G : 𝕄) : Continuous (evol G) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_evol G u).continuousAt

/-- `u ↦ e^{-i(1-u)B} E e^{-iuB}` is continuous. -/
theorem continuous_integrand (B E : 𝕄) :
    Continuous (fun u : ℝ ↦ evol B (1 - u) * E * evol B u) :=
  (((continuous_evol B).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (continuous_evol B)

/-- The derivative of `X ↦ e^{-iX}` at `B`, as a linear map: `E ↦ -i∫₀¹ e^{-i(1-u)B} E e^{-iuB} du`.
-/
def evolDeriv (B : 𝕄) : 𝕄 →L[ℂ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun E ↦ -I • ∫ u in (0 : ℝ)..1, evol B (1 - u) * E * evol B u
      map_add' := by
        intro E F
        simp only [mul_add, add_mul]
        rw [intervalIntegral.integral_add
          ((continuous_integrand B E).intervalIntegrable 0 1)
          ((continuous_integrand B F).intervalIntegrable 0 1), smul_add]
      map_smul' := by
        intro c E
        simp only [mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul]
        exact smul_comm _ _ _ }

/-- `evolDeriv B E = -i∫₀¹ e^{-i(1-u)B} E e^{-iuB} du`. -/
theorem evolDeriv_apply (B E : 𝕄) :
    evolDeriv B E = -I • ∫ u in (0 : ℝ)..1, evol B (1 - u) * E * evol B u := rfl

/-- Assuming Bhatia, Example X.4.2(v), Duhamel's formula along a curve is
`(e^{-iΩ})' = -i∫₀¹ e^{-i(1-u)Ω} Ω' e^{-iuΩ} du`, for a derivative within any set. -/
theorem hasDerivWithinAt_evol_curve (hExp : Bhatia_Example_X_4_2_v)
    {Ω : ℝ → 𝕄} {D : 𝕄} {S : Set ℝ} {s : ℝ}
    (hd : HasDerivWithinAt Ω D S s) :
    HasDerivWithinAt (fun t ↦ exp (-I • Ω t)) (evolDeriv (Ω s) D) S s := by
  obtain ⟨L, hL, hformula⟩ := hExp d (-I • Ω s)
  have h := hL.comp_hasDerivWithinAt s (hd.const_smul (-I))
  change HasDerivWithinAt _ (L (-I • D)) _ _ at h
  rw [hformula] at h
  simpa only [evolDeriv_apply, evol, frozenEvolution, mul_smul_comm, smul_mul_assoc,
    intervalIntegral.integral_smul] using h

end RoundedClocks.EndValue
