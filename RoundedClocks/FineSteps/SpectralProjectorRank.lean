/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import Mathlib
public import RoundedClocks.Definitions

/-! # Spectral-set congruence (Remark 3.8)

Spectral projectors agree when their selected sets intersect the spectrum in the same points.
Remark 3.8 uses this congruence to identify the projectors for the intervals in its eigenvalue
counting argument.
-/

@[expose] public section

noncomputable section

namespace RoundedClocks

/-- Spectral projectors depend only on the intersection of the selected set with the spectrum. -/
theorem spectralProjector_congr_spectrum {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) {S T : Set ℂ}
    (h : ∀ z ∈ spectrum ℂ A, z ∈ S ↔ z ∈ T) :
    spectralProjector A S = spectralProjector A T := by
  unfold spectralProjector
  congr 2
  apply iSup_congr
  intro z
  by_cases hz : z ∈ spectrum ℂ A
  · simp only [h z hz]
  · have he : Module.End.eigenspace
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A).toLinearMap z = ⊥ := by
      by_contra hn
      have hm := Module.End.hasEigenvalue_iff_mem_spectrum.mp hn
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.spectrum_toLpLin] at hm
      exact hz hm
    simp only [he, iSup_bot]

end RoundedClocks
