/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Citations
public import RoundedClocks.UnitSteps.WalkLeakage.LogarithmUniqueness

/-! # Lemma A.2: the Hermitian logarithm and its derivatives

The spectral theorem constructs the logarithm, and injectivity on the phase interval gives
uniqueness. A constant phase puts the nearby spectra in the principal branch. The resolvent
integral and its two derivatives give (A.3); the chord estimate and two scalar quadratures give
the derivative bounds. The sections below follow these steps.
-/

@[expose] public section
noncomputable section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
namespace RoundedClocks.WalkLog
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Lemma A.2: the logarithm of one unitary matrix

The first two sentences of the proof of Lemma A.2, for one unitary `W` with spectrum in
`{e^{-iθ} : θ ∈ [a, a+w]}`. The spectral theorem gives `W = ∑_j e^{-iθ_j} P_j` with
`θ_j ∈ [a, a+w]`, so `H = ∑_j θ_j P_j` is Hermitian with spectrum in `[a, a+w]` and `e^{-iH} = W`
(`walk_log_pointwise`). As `θ ↦ e^{-iθ}` is injective for `θ ∈ [a, a+w]`, `H` is the only such
matrix (`walk_log_unique`).
-/

/-- The first sentence of the proof of Lemma A.2: if every eigenvalue of the unitary `U` is
`e^{-iθ}` with `θ ∈ [a, a+w]`, then `H = ∑_j θ_j P_j`, constructed by continuous functional
calculus, is Hermitian with spectrum in `[a, a+w]` and `e^{-iH} = U`. -/
theorem walk_log_pointwise (a w : ℝ)
    (U : 𝕄) (hu : IsUnitary U)
    (harc : ∀ z ∈ spectrum ℂ U,
      ∃ θ ∈ Icc a (a + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ H : 𝕄, ∃ _hH : H.IsHermitian,
      HasRealSpectrumIn H (Icc a (a + w)) ∧ NormedSpace.exp (-I • H) = U := by
  classical
  have hn : IsStarNormal U := isStarNormal_of_mem_unitary hu
  let θ : ℂ → ℝ := fun z ↦ if hz : z ∈ spectrum ℂ U then (harc z hz).choose else a
  have hθ (z : ℂ) (hz : z ∈ spectrum ℂ U) :
      θ z ∈ Icc a (a + w) ∧ z = Complex.exp (-I * (θ z : ℂ)) := by
    simpa only [θ, dif_pos hz] using (harc z hz).choose_spec
  let f : ℂ → ℂ := fun z ↦ (θ z : ℂ)
  have hc := (Matrix.finite_spectrum U).continuousOn f
  refine ⟨cfc f U, ?_, ?_, ?_⟩
  · change star (cfc f U) = cfc f U
    rw [← cfc_star]
    exact cfc_congr fun z _ ↦ by simp [f]
  · intro x hx
    have hspec : (x : ℂ) ∈ spectrum ℂ (cfc f U) := (spectrum.algebraMap_mem_iff ℂ).mpr hx
    rw [cfc_map_spectrum f U hn hc] at hspec
    obtain ⟨z, hz, heq⟩ := hspec
    rw [← Complex.ofReal_injective heq]
    exact (hθ z hz).1
  · rw [← cfc_smul (-I) f U hc, ← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp (R := ℂ) Complex.exp (fun z : ℂ ↦ -I • f z) U hn
        Complex.continuous_exp.continuousOn (hc.const_smul (-I))]
    conv_rhs => rw [← cfc_id ℂ U]
    exact cfc_congr fun z hz ↦ ((hθ z hz).2).symm

/-- `e^{-iH}` is the functional calculus of `z ↦ e^{-iz}` at a Hermitian `H`. -/
theorem exp_eq_cfc (H : 𝕄) (hH : H.IsHermitian) :
    NormedSpace.exp (-I • H) = cfc (fun z : ℂ ↦ Complex.exp (-I * z)) H := by
  have := (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).isStarNormal
  rw [cfc_comp_const_mul (-I) Complex.exp H Complex.continuous_exp.continuousOn,
    CFC.complex_exp_eq_normedSpace_exp]

/-- The second sentence of the proof of Lemma A.2: as `θ ↦ e^{-iθ}` is injective for `θ ∈ [a, a+w]`,
a Hermitian matrix with spectrum in `[a, a+w]` is determined by its exponential. -/
theorem walk_log_unique {A B : 𝕄} {a w : ℝ} (hw : w < 2 * π)
    (hA : IsHermitian A) (hAw : HasRealSpectrumIn A (Icc a (a + w)))
    (hB : IsHermitian B) (hBw : HasRealSpectrumIn B (Icc a (a + w)))
    (he : NormedSpace.exp (-I • A) = NormedSpace.exp (-I • B)) : A = B := by
  let δ := (2 * π - w) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  apply WalkLeakage.logarithm_unique (α := a - δ) hA hB
  · intro x hx
    exact ⟨(sub_lt_self a hδ).trans_le (hAw hx).1, by
      dsimp only [δ]
      linarith [(hAw hx).2]⟩
  · intro x hx
    exact ⟨(sub_lt_self a hδ).trans_le (hBw hx).1, by
      dsimp only [δ]
      linarith [(hBw hx).2]⟩
  · exact he

/-! ## Lemma A.2: invertibility of `1 + u(W - 1)`

The integral formula `Log z = ∫₀¹ (z-1)(1+u(z-1))⁻¹ du` needs `1 + u(z-1) ≠ 0` for `0 ≤ u ≤ 1`,
which holds for `z ∉ (-∞, 0]`. After the constant phase of the proof, every eigenvalue of `W(s)`
for `s` near `s₀` is `e^{-iφ}` with `|φ| < π`, so every `1 + u(W(s) - 1)` is invertible.
-/

/-- `e^{-iφ} ∉ (-∞, 0]` for `|φ| < π`. -/
theorem phase_mem_slitPlane {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    Complex.exp (-I * (φ : ℂ)) ∈ Complex.slitPlane := by
  have him : (-I * (φ : ℂ)).im = -φ := by simp
  rw [Complex.exp_mem_slitPlane, him,
    (toIocMod_eq_self Real.two_pi_pos).2
      (show -φ ∈ Ioc (-π) (-π + 2 * π) from
        ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)]
  linarith [hφ.1]

/-- `1 + u(z - 1) ≠ 0` for `z ∉ (-∞, 0]` and `0 ≤ u ≤ 1`. -/
theorem chord_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1 + u • (z - 1) ≠ 0 := by
  have hz' : 1 + (z - 1) ∈ Complex.slitPlane := by simpa using hz
  exact Complex.slitPlane_ne_zero
    (StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hz' hu.1 hu.2)

/-- The functional calculus of `z ↦ 1 + u(z - 1)` at `V` is `1 + u(V - 1)`. -/
theorem cfc_chord {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal V] (u : ℝ) :
    cfc (fun z : ℂ ↦ 1 + u • (z - 1)) V = 1 + u • (V - 1) := by
  rw [cfc_const_add (p := IsStarNormal) 1 _ V (by fun_prop) inferInstance,
    cfc_smul u _ V (by fun_prop), cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ 1) V,
    cfc_id' ℂ V, cfc_const (p := IsStarNormal) 1 V]
  simp only [map_one]

/-! ## Lemma A.2: differentiating the integral formula

With `S_u = (1 + u(W - 1))⁻¹`, the identities `u(W-1)S_u = 1 - S_u` and `∂_s S_u = -u S_u W' S_u`
turn the first line of (A.3) into the second and the second into the third. Differentiation under
the integral sign then shows that `∫₀¹ (W-1) S_u du` is twice continuously differentiable on a
closed interval. Here `walkLogResolvent W u` is `S_u`.
-/

section Resolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The `S_u = (1 + u(V - 1))⁻¹` of the proof of Lemma A.2. `Ring.inverse` returns `0` when
`1 + u(V - 1)` is not invertible; every use proves invertibility first. -/
def walkLogResolvent (V : A) (t : ℝ) : A := Ring.inverse (1 + t • (V - 1))

omit [CompleteSpace A] in
/-- `u(V - 1)S_u = 1 - S_u`, also at `u = 0`. -/
theorem walkLogResolvent_mul_sub (V : A) (u : ℝ)
    (hu : IsUnit (1 + u • (V - 1))) :
    u • ((V - 1) * walkLogResolvent V u) = 1 - walkLogResolvent V u := by
  have hsum := Ring.mul_inverse_cancel _ hu
  change (1 + u • (V - 1)) * walkLogResolvent V u = 1 at hsum
  rw [add_mul, one_mul, smul_mul_assoc] at hsum
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hsum)

/-- `(V⁻¹)' = -V⁻¹ V' V⁻¹` along a path of invertible elements. -/
theorem hasDerivWithinAt_ringInverse_path {V : ℝ → A} {D : A} {s : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s) (hu : IsUnit (V s)) :
    HasDerivWithinAt (fun r ↦ Ring.inverse (V r))
      (-(Ring.inverse (V s) * D * Ring.inverse (V s))) S s := by
  obtain ⟨u, hu⟩ := hu
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hi
  simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ← hu, Ring.inverse_unit] using hi.comp_hasDerivWithinAt s hV

/-- `∂_s S_u = -u S_u V' S_u`. -/
theorem hasDerivWithinAt_walkLogResolvent {V : ℝ → A} {D : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt (fun r ↦ walkLogResolvent (V r) t)
      (-t • (walkLogResolvent (V s) t * D * walkLogResolvent (V s) t)) S s := by
  simpa only [walkLogResolvent, mul_smul_comm, smul_mul_assoc, neg_smul] using
    hasDerivWithinAt_ringInverse_path (((hV.sub_const 1).const_smul t).const_add 1) hu

/-- From the first line of (A.3) to the second: `((V - 1)S_u)' = S_u V' S_u`, as
`u(V - 1)S_u = 1 - S_u`. -/
theorem hasDerivWithinAt_walkLogIntegrand {V : ℝ → A} {D : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt (fun r ↦ (V r - 1) * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * D * walkLogResolvent (V s) t) S s := by
  let Z := walkLogResolvent (V s) t
  have hmul := walkLogResolvent_mul_sub (V s) t hu
  have hid : 1 - t • ((V s - 1) * Z) = Z := by
    change 1 - t • ((V s - 1) * walkLogResolvent (V s) t) = _
    rw [hmul, sub_sub_cancel]
  have hd := (hV.sub_const 1).mul (hasDerivWithinAt_walkLogResolvent hV hu)
  convert hd using 1
  change Z * D * Z = D * Z + (V s - 1) * (-t • (Z * D * Z))
  calc
    Z * D * Z = (1 - t • ((V s - 1) * Z)) * D * Z := by rw [hid]
    _ = _ := by
      simp only [add_mul, neg_mul, one_mul, smul_mul_assoc, mul_smul_comm, neg_smul,
        mul_neg,
        mul_assoc, sub_eq_add_neg]

/-- `(s, u) ↦ S_u(V(s))` is jointly continuous where `1 + u(V(s) - 1)` is invertible. -/
theorem continuousOn_walkLogResolvent {V : ℝ → A} {S : Set ℝ}
    (hV : ContinuousOn V S)
    (hu : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V s - 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hh : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + p.2 • (V p.1 - 1))
      (S ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuous_snd.continuousOn.smul (hv.sub continuousOn_const))
  intro p hp
  have hi := (differentiableAt_inverse (𝕜 := ℝ) (hu p.1 hp.1 p.2 hp.2)).continuousAt
  exact hi.comp_continuousWithinAt
    (f := fun q : ℝ × ℝ ↦ 1 + q.2 • (V q.1 - 1)) (hh p hp)

/-- From the second line of (A.3) to the third:
`(S_u D S_u)' = S_u D' S_u - u(S_u V' S_u D S_u + S_u D S_u V' S_u)`; with `D = V'` the last two
terms are equal. -/
theorem hasDerivWithinAt_walkLogSandwich {V D : ℝ → A} {Vd Dd : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V Vd S s)
    (hD : HasDerivWithinAt D Dd S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt
      (fun r ↦ walkLogResolvent (V r) t * D r * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * Dd * walkLogResolvent (V s) t -
        t • (walkLogResolvent (V s) t * Vd * walkLogResolvent (V s) t *
          D s * walkLogResolvent (V s) t +
          walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t *
          Vd * walkLogResolvent (V s) t)) S s := by
  have hZ := hasDerivWithinAt_walkLogResolvent hV hu
  convert (hZ.mul hD).mul hZ using 1 ;
    simp only [Pi.mul_apply, add_mul, smul_mul_assoc, mul_smul_comm, neg_smul,
      neg_mul, mul_neg, smul_add, mul_assoc] ; abel

end Resolvent

/-- The integral `∫₀¹ (V - 1) S_u du` in the first line of (A.3). -/
def walkLogIntegral {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :=
  ∫ t : ℝ in (0 : ℝ)..1, (V - 1) * walkLogResolvent V t

/-- Assuming Dieudonné (8.11.2), differentiation under the integral sign over `0 ≤ u ≤ 1`
on the open parameter interval `(a,b)`. -/
theorem hasDerivAt_integral_compact_rectangle (hLeibniz : Dieudonne_8_11_2)
    {F F' : ℝ → ℝ → 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Ioo a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ F y t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t : ℝ in (0 : ℝ)..1, F x t)
      (∫ t : ℝ in (0 : ℝ)..1, F' s t) s := by
  exact (hLeibniz d F F' 0 1 (Ioo a b) zero_le_one isOpen_Ioo
    (hF.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (hF'.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) hd).2 s hs

section CompactCalculus

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- An integrand that is jointly continuous on a closed rectangle has a continuous integral over
`0 ≤ u ≤ 1`, also at the ends of the parameter interval. -/
theorem continuousOn_integral_rectangle {F : ℝ → ℝ → A} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s ↦ ∫ u : ℝ in (0 : ℝ)..1, F s u) (Icc a b) := by
  let f : Icc a b → ℝ → A := fun s u ↦ F s (max 0 (min 1 u))
  have hf : Continuous (Function.uncurry f) :=
    hF.comp_continuous (f := fun p : Icc a b × ℝ ↦ (p.1.val, max 0 (min 1 p.2)))
      (by fun_prop) (fun p ↦ ⟨p.1.property, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  apply continuousOn_iff_continuous_restrict.mpr
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).congr
  intro s
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  simp only [f, min_eq_right hu.2, max_eq_right hu.1]

/-- A continuous function whose derivative in the open interval extends continuously to `[a,b]` has
that derivative within `[a,b]` at every point, also at `a` and `b`. -/
theorem hasDerivWithinAt_Icc_of_continuous_derivative {F G : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt F (G s) (Icc a b) s := by
  have ht : Tendsto (fun x ↦ deriv F x) (𝓝[Ioo a b] s) (𝓝 (G s)) := by
    apply ((hG s hs).mono Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).deriv.symm
  have ht' : Tendsto (fun x ↦ fderiv ℝ F x) (𝓝[Ioo a b] s)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (G s))) := by
    simp only [← toSpanSingleton_deriv]
    exact (ContinuousLinearMap.toSpanSingletonCLE : A ≃L[ℝ] (ℝ →L[ℝ] A)).continuous
      |>.continuousAt |>.tendsto |>.comp ht
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo
    (fun x hx ↦ (hF x (by simpa [closure_Ioo hab.ne] using hx)).mono
      Ioo_subset_Icc_self) ht'
  rw [closure_Ioo hab.ne] at hh
  exact hh

/-- A function with two successive continuous derivatives on `[a,b]` in this sense is twice
continuously differentiable on `[a,b]`. -/
theorem contDiffOn_two_of_integral_derivatives {F G H : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hH : ContinuousOn H (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s)
    (hdd : ∀ s ∈ Ioo a b, HasDerivAt G (H s) s) :
    ContDiffOn ℝ 2 F (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt F (G s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt G (H s) (Icc a b) s) := by
  have hdw := fun (s : ℝ) (hs : s ∈ Icc a b) ↦
    hasDerivWithinAt_Icc_of_continuous_derivative hab hF hG hd hs
  have hddw := fun (s : ℝ) (hs : s ∈ Icc a b) ↦
    hasDerivWithinAt_Icc_of_continuous_derivative hab hG hH hdd hs
  have huniq := uniqueDiffOn_Icc hab
  have step {n : WithTop ℕ∞} (hn : n ≠ ⊤) {f g : ℝ → A}
      (hg : ContDiffOn ℝ n g (Icc a b))
      (hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (g s) (Icc a b) s) :
      ContDiffOn ℝ (n + 1) f (Icc a b) := by
    rw [contDiffOn_succ_iff_derivWithin huniq]
    exact ⟨fun s hs ↦ (hd s hs).differentiableWithinAt, fun h ↦ (hn h).elim,
      hg.congr fun s hs ↦ (hd s hs).derivWithin (huniq s hs)⟩
  exact ⟨step (by simp) (step (by simp) (contDiffOn_zero.mpr hH) hddw) hdw, hdw, hddw⟩

end CompactCalculus

section IntegralDerivatives

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The integral `∫₀¹ S_u D S_u du` in the second line of (A.3), without the factor `i`; the paper
has `D = W'`. -/
def walkLogFirstIntegral (V D : A) : A :=
  ∫ u : ℝ in (0 : ℝ)..1, walkLogResolvent V u * D * walkLogResolvent V u

/-- The integral `∫₀¹ (S_u E S_u - 2u S_u D S_u D S_u) du` in the third line of (A.3), without the
factor `i`; the paper has `D = W'` and `E = W''`. -/
def walkLogSecondIntegral (V D E : A) : A :=
  ∫ u : ℝ in (0 : ℝ)..1, walkLogResolvent V u * E * walkLogResolvent V u -
    (2 * u) • (walkLogResolvent V u * D * walkLogResolvent V u * D * walkLogResolvent V u)

end IntegralDerivatives

/-- Assuming Dieudonné (8.11.2), equation (A.3) for a `C²` family `V`, with `D = V'` and `E = V''`
taken within the interval. -/
theorem walkLogIntegral_contDiffOn_of_contDiffOn (hLeibniz : Dieudonne_8_11_2)
    {V : ℝ → 𝕄} {a b : ℝ}
    (hab : a < b) (hc : ContDiffOn ℝ 2 V (Icc a b))
    (hu : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    let D := derivWithin V (Icc a b)
    let E := derivWithin D (Icc a b)
    ContDiffOn ℝ 2 (fun s ↦ walkLogIntegral (V s)) (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogIntegral (V t))
        (walkLogFirstIntegral (V s) (D s)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogFirstIntegral (V t) (D t))
        (walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) s) := by
  intro D E
  have huniq := uniqueDiffOn_Icc hab
  have hD : ContDiffOn ℝ 1 D (Icc a b) := hc.derivWithin huniq (by norm_num)
  have hE : ContinuousOn E (Icc a b) := hD.continuousOn_derivWithin huniq (by norm_num)
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt V (D s) s :=
    ((hc.differentiableOn (by norm_num) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hdd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt D (E s) s :=
    ((hD.differentiableOn (by norm_num) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hV := hc.continuousOn
  have hD := hD.continuousOn
  have hZ := continuousOn_walkLogResolvent hV hu
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  let F := fun s u ↦ (V s - 1) * walkLogResolvent (V s) u
  let G := fun s u ↦ walkLogResolvent (V s) u * D s * walkLogResolvent (V s) u
  let J := fun s u ↦ walkLogResolvent (V s) u * E s * walkLogResolvent (V s) u -
    (2 * u) • (walkLogResolvent (V s) u * D s * walkLogResolvent (V s) u *
      D s * walkLogResolvent (V s) u)
  have hFint : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (hv.sub continuousOn_const).mul hZ
  have hGint : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    (hZ.mul hd').mul hZ
  have he' := hE.comp continuous_fst.continuousOn (fun p hp ↦ hp.1 :
    MapsTo Prod.fst (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b))
  have hHint : ContinuousOn (Function.uncurry J) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((hZ.mul he').mul hZ).sub ((continuousOn_const.mul continuous_snd.continuousOn).smul
      ((((hZ.mul hd').mul hZ).mul hd').mul hZ))
  have hF := continuousOn_integral_rectangle hFint
  have hG := continuousOn_integral_rectangle hGint
  have hH := continuousOn_integral_rectangle hHint
  have hfirst (s : ℝ) (hs : s ∈ Ioo a b) :=
    hasDerivAt_integral_compact_rectangle hLeibniz hs hFint hGint (by
      intro x hx t ht
      exact (hasDerivWithinAt_walkLogIntegrand (S := Set.univ)
        (hd x hx).hasDerivWithinAt (hu x ⟨hx.1.le, hx.2.le⟩ t ht)).hasDerivAt (by simp))
  have hsecond (s : ℝ) (hs : s ∈ Ioo a b) :=
    hasDerivAt_integral_compact_rectangle hLeibniz hs hGint hHint (by
      intro x hx t ht
      have hh := hasDerivWithinAt_walkLogSandwich (S := Set.univ) (hd x hx).hasDerivWithinAt
        (hdd x hx).hasDerivWithinAt (hu x ⟨hx.1.le, hx.2.le⟩ t ht)
      rw [← two_smul ℝ, smul_smul, mul_comm t 2] at hh
      exact hh.hasDerivAt (by simp))
  obtain ⟨hc, hdw, hddw⟩ := contDiffOn_two_of_integral_derivatives hab hF hG hH hfirst hsecond
  exact ⟨hc, hdw, hddw⟩


/-! ## Lemma A.2: equation (A.3) near a point

Fix `s₀ ∈ [0,1]`. The paper multiplies `W` by a constant phase so that `a(s₀) = -w/2`. Here the
phase is `c = e^{iμ}` with `μ = a(s₀) + w/2`, and `V = cW`. For `s` near `s₀`,
`H = μ + i∫₀¹ (V-1) S_u du` with `S_u = (1+u(V-1))⁻¹`, which is the first line of (A.3).
Differentiating twice under the integral gives the second and third lines and shows that `H` is
twice continuously differentiable.
-/

/-- `e^{iμ} e^{-iH}` is the functional calculus of `z ↦ e^{iμ} e^{-iz}` at a Hermitian `H`. -/
theorem phase_exp_eq_cfc (H : 𝕄) (hH : H.IsHermitian) (μ : ℝ) :
    Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H) =
      cfc (fun z : ℂ ↦ Complex.exp (I * (μ : ℂ)) * Complex.exp (-I * z)) H := by
  rw [exp_eq_cfc H hH, ← cfc_smul (Complex.exp (I * (μ : ℂ))) _ H
    ((Matrix.finite_spectrum H).continuousOn _)]
  rfl

/-- Multiplication by a scalar phase preserves unitarity. -/
theorem phase_unitary {U : 𝕄} (hU : IsUnitary U) (μ : ℝ) :
    IsUnitary (Complex.exp (I * (μ : ℂ)) • U) := by
  apply Unitary.smul_mem_of_mem _ hU
  rw [Unitary.mem_iff_star_mul_self]
  simp [← Complex.exp_conj, ← Complex.exp_add]

/-- The eigenvalues after the constant phase are `e^{-i(θ-μ)}`. -/
theorem phase_spectrum {H : 𝕄} (hH : H.IsHermitian) (μ : ℝ) {S : Set ℝ}
    (hwin : HasRealSpectrumIn H S) :
    ∀ z ∈ spectrum ℂ (Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H)),
      ∃ θ ∈ S, z = Complex.exp (-I * ((θ - μ : ℝ) : ℂ)) := by
  rw [phase_exp_eq_cfc H hH μ, cfc_map_spectrum _ H
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).isStarNormal
    ((Matrix.finite_spectrum H).continuousOn _)]
  rintro _ ⟨z, hz, rfl⟩
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  refine ⟨z.re, hwin (hs.spectrumRestricts.apply_mem hz), ?_⟩
  dsimp only
  rw [hs.mem_spectrum_eq_re hz, ← Complex.exp_add]
  simp only [Complex.ofReal_re]
  congr 1
  push_cast
  ring

/-- A centered Hermitian spectrum in `(μ-π,μ+π)` puts the rotated unitary in the slit plane. -/
theorem phase_spectrum_slit {H : 𝕄} (hH : H.IsHermitian) {μ : ℝ}
    (hwin : HasRealSpectrumIn H (Ioo (μ - π) (μ + π))) :
    spectrum ℂ (Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H)) ⊆
      Complex.slitPlane := by
  intro z hz
  obtain ⟨θ, hθ, rfl⟩ := phase_spectrum hH μ hwin z hz
  exact phase_mem_slitPlane ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- The principal logarithm at one point: if the spectrum of the Hermitian `H` lies in `(μ-π, μ+π)`,
then `H = μ + i Log V` for `V = e^{iμ} e^{-iH}`. -/
theorem phase_log_recovery {H : 𝕄} {μ : ℝ} (hH : H.IsHermitian)
    (hwin : HasRealSpectrumIn H (Ioo (μ - π) (μ + π))) :
    H = (μ : ℂ) • 1 + I • cfc Complex.log
      (Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (I * (μ : ℂ)) * Complex.exp (-I * z)
  letI : IsStarNormal H := (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).isStarNormal
  have hf := (Matrix.finite_spectrum H).continuousOn f
  have hphase (θ : ℝ) : f (θ : ℂ) = Complex.exp (-I * ((θ - μ : ℝ) : ℂ)) := by
    dsimp [f]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  letI : IsStarNormal (cfc f H) := cfc_predicate f H
  rw [phase_exp_eq_cfc H hH μ,
    ← cfc_comp (R := ℂ) Complex.log f H (inferInstance : IsStarNormal H)
      (((Matrix.finite_spectrum H).image f).continuousOn _) hf,
    ← cfc_smul I _ H ((Matrix.finite_spectrum H).continuousOn _)]
  have hc : (μ : ℂ) • (1 : 𝕄) = cfc (fun _ : ℂ ↦ (μ : ℂ)) H := by
    rw [cfc_const (p := IsStarNormal) (μ : ℂ) H inferInstance]
    exact (Algebra.algebraMap_eq_smul_one (μ : ℂ)).symm
  rw [hc, ← cfc_add H _ _ ((Matrix.finite_spectrum H).continuousOn _)
    ((Matrix.finite_spectrum H).continuousOn _)]
  conv_lhs => rw [← cfc_id' ℂ H]
  apply cfc_congr
  intro z hz
  have hθ : z.re ∈ Ioo (μ - π) (μ + π) := hwin (hs.spectrumRestricts.apply_mem hz)
  rw [hs.mem_spectrum_eq_re hz]
  change (z.re : ℂ) = (μ : ℂ) + I * Complex.log (f (z.re : ℂ))
  rw [hphase, Complex.log_exp]
  · push_cast
    rw [← mul_assoc, mul_neg, I_mul_I]
    simp
  · simp only [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith [hθ.2]
  · simp only [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith [hθ.1]

/-- Assuming Higham, Theorem 11.1, and Dieudonné (8.11.2), equation (A.3) for `s` near `s₀`. On an
interval `K` that contains `s₀` and is a neighbourhood of `s₀` in `[0,1]`, with `μ = a(s₀) + w/2`
and `V = e^{iμ} W`: `H = μ + i∫₀¹ (V-1) S_u du` (first line), this function is `C²`, and its first
and second derivatives are `i∫₀¹ S_u V' S_u du` and `i∫₀¹ (S_u V'' S_u - 2u S_u V' S_u V' S_u) du`
(second and third lines). -/
theorem exists_local_walkLogIntegral_contDiffOn
    (hHigham : Higham_Theorem_11_1) (hLeibniz : Dieudonne_8_11_2)
    {H W : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ}
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hc : IsC2Family W) (hW : IsUnitaryFamily W 0 1)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp (-I • H s) = W s)
    (hwindow : ∀ s ∈ Icc (0 : ℝ) 1, HasRealSpectrumIn (H s) (Icc (a s) (a s + w)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0,
      let K := Icc (max 0 (s₀ - δ)) (min 1 (s₀ + δ))
      let μ := a s₀ + w / 2
      let V := fun s ↦ Complex.exp (I * (μ : ℂ)) • W s
      let D := derivWithin V K
      let E := derivWithin D K
      let F := fun s ↦ (μ : ℂ) • (1 : 𝕄) + I • walkLogIntegral (V s)
      max 0 (s₀ - δ) < min 1 (s₀ + δ) ∧
      K ∈ 𝓝[Icc (0 : ℝ) 1] s₀ ∧ s₀ ∈ K ∧
      ContDiffOn ℝ 2 F K ∧ EqOn H F K ∧
      (∀ s ∈ K, HasDerivWithinAt F (I • walkLogFirstIntegral (V s) (D s)) K s) ∧
      (∀ s ∈ K, HasDerivWithinAt (fun t ↦ I • walkLogFirstIntegral (V t) (D t))
        (I • walkLogSecondIntegral (V s) (D s) (E s)) K s) := by
  obtain ⟨ρ, hρ, heρ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((ha s₀ hs₀) (Metric.ball_mem_nhds (a s₀) (by linarith : 0 < (π - w / 2) / 2)))
  let δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  let l := max 0 (s₀ - δ)
  let r := min 1 (s₀ + δ)
  let K := Icc l r
  let μ := a s₀ + w / 2
  let V := fun s ↦ Complex.exp (I * (μ : ℂ)) • W s
  have hlr : l < r := by
    dsimp [l, r]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hs₀.1, hs₀.2]
  have hsub : K ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdist (s : ℝ) (hs : s ∈ K) : dist s s₀ < ρ := by
    rw [Real.dist_eq, abs_lt]
    have hl := (le_max_right _ _).trans hs.1
    have hr := hs.2.trans (min_le_right _ _)
    dsimp [δ] at hl hr
    constructor <;> linarith
  have hwin (s : ℝ) (hs : s ∈ K) :
      HasRealSpectrumIn (H s) (Ioo (μ - π) (μ + π)) := by
    intro θ hθ
    have ht := hwindow s (hsub hs) hθ
    have hb : |a s - a s₀| < (π - w / 2) / 2 := by
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using
        heρ ⟨hdist s hs, hsub hs⟩
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
    dsimp [μ]
    constructor <;> linarith [ht.1, ht.2]
  have hslit (s : ℝ) (hs : s ∈ K) : spectrum ℂ (V s) ⊆ Complex.slitPlane := by
    dsimp [V]
    rw [← he s (hsub hs)]
    exact phase_spectrum_slit (hH s (hsub hs)) (hwin s hs)
  have hu (s : ℝ) (hs : s ∈ K) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      IsUnit (1 + u • (V s - 1)) := by
    letI := isStarNormal_of_mem_unitary (phase_unitary (hW (hsub hs)) μ)
    rw [← cfc_chord (V s) u]
    exact isUnit_cfc _ _ (by fun_prop) inferInstance (fun z hz ↦ chord_ne_zero (hslit s hs hz) hu)
  have hEq : EqOn H (fun s ↦ (μ : ℂ) • 1 + I • walkLogIntegral (V s)) K := by
    intro s hs
    have hi := phase_log_recovery (hH s (hsub hs)) (hwin s hs)
    rw [he s (hsub hs)] at hi
    rw [hHigham d _ (phase_unitary (hW (hsub hs)) μ) (hslit s hs)] at hi
    exact hi
  have hcV : ContDiffOn ℝ 2 V K := (hc.mono hsub).const_smul _
  obtain ⟨hF, hd, hdd⟩ :=
    walkLogIntegral_contDiffOn_of_contDiffOn hLeibniz hlr hcV hu
  have hmem : K ∈ 𝓝[Icc (0 : ℝ) 1] s₀ := by
    apply mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith : s₀ - δ < s₀)
        (by linarith : s₀ < s₀ + δ))))
    intro s hs
    exact ⟨max_le hs.1.1 hs.2.1, le_min hs.1.2 hs.2.2⟩
  refine ⟨δ, hδ, hlr, hmem, ?_, contDiffOn_const.add (hF.const_smul I), hEq,
    ?_, ?_⟩
  · exact ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  · intro s hs
    exact ((hd s hs).const_smul I).const_add _
  · intro s hs
    exact (hdd s hs).const_smul I

/-- Assuming Higham, Theorem 11.1, and Dieudonné (8.11.2), the second and third lines of (A.3) at
`s₀`, with `c = e^{i(a(s₀)+w/2)}` and `S_u = (1+u(cW(s₀)-1))⁻¹`: `H'(s₀) = i∫₀¹ S_u (cW') S_u du`
and `H''(s₀) = i∫₀¹ (S_u (cW'') S_u - 2u S_u (cW') S_u (cW') S_u) du`. -/
theorem walk_log_local_derivatives (hHigham : Higham_Theorem_11_1) (hLeibniz : Dieudonne_8_11_2)
    {H W : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ}
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hc : IsC2Family W) (hW : IsUnitaryFamily W 0 1)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp (-I • H s) = W s)
    (hwindow : ∀ s ∈ Icc (0 : ℝ) 1, HasRealSpectrumIn (H s) (Icc (a s) (a s + w))) :
    IsC2Family H ∧ ∀ s₀ ∈ Icc (0 : ℝ) 1,
      let c := Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ))
      ∂H s₀ = I • walkLogFirstIntegral (c • W s₀) (c • ∂W s₀) ∧
      ∂∂H s₀ = I • walkLogSecondIntegral (c • W s₀) (c • ∂W s₀) (c • ∂∂W s₀) := by
  have hcH : IsC2Family H := by
    intro s hs
    obtain ⟨δ, hδ, hlr, hmem, hsK, hF, hEq, hd, hdd⟩ :=
      exists_local_walkLogIntegral_contDiffOn hHigham hLeibniz hw ha hc hW hH he hwindow hs
    exact ((hF s hsK).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (mem_of_superset hmem fun t ht ↦ hEq ht) (hEq hsK)
  refine ⟨hcH, ?_⟩
  intro s₀ hs₀ c
  obtain ⟨δ, hδ, hlr, hmem, hsK, hF, hEq, hd, hdd⟩ :=
    exists_local_walkLogIntegral_contDiffOn hHigham hLeibniz hw ha hc hW hH he hwindow hs₀
  let K := Icc (max 0 (s₀ - δ)) (min 1 (s₀ + δ))
  let V := fun s ↦ c • W s
  let D := derivWithin V K
  let E := derivWithin D K
  let G := fun s ↦ I • walkLogFirstIntegral (V s) (D s)
  have hsub : K ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have huniq := uniqueDiffOn_Icc hlr
  have huniq01 := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hWd := hc.differentiableOn (by norm_num)
  have hcD : ContDiffOn ℝ 1 (∂W) (Icc (0 : ℝ) 1) :=
    hc.derivWithin huniq01 (by norm_num)
  have hWdd := hcD.differentiableOn (by norm_num)
  -- On `K`, `V' = cW'` and `V'' = cW''`.
  have hD : EqOn D (fun s ↦ c • ∂W s) K := by
    intro s hs
    exact (((hWd s (hsub hs)).hasDerivWithinAt.const_smul c).mono hsub)
      |>.derivWithin (huniq s hs)
  have hE : EqOn E (fun s ↦ c • ∂∂W s) K := by
    intro s hs
    have ht := ((hWdd s (hsub hs)).hasDerivWithinAt.const_smul c).mono hsub
    exact (ht.congr hD (hD hs)).derivWithin (huniq s hs)
  -- The second line of (A.3) on `K`: `H' = i∫₀¹ S_u V' S_u du`.
  have hG : EqOn (∂H) G K := by
    intro s hs
    have hdH := (hd s hs).congr hEq (hEq hs)
    have hlocal := hdH.derivWithin (huniq s hs)
    have hglobal := derivWithin_subset hsub (huniq s hs)
      (hcH.differentiableOn (by norm_num) s (hsub hs))
    exact hglobal.symm.trans hlocal
  have hfirst : ∂H s₀ = G s₀ := hG hsK
  -- The third line of (A.3) at `s₀`.
  have hsecond : ∂∂H s₀ = I • walkLogSecondIntegral (V s₀) (D s₀) (E s₀) := by
    exact (((hdd s₀ hsK).congr hG (hG hsK)).mono_of_mem_nhdsWithin hmem)
      |>.derivWithin (huniq01 s₀ hs₀)
  dsimp [G] at hfirst
  rw [hD hsK] at hfirst hsecond
  rw [hE hsK] at hsecond
  exact ⟨hfirst, hsecond⟩

/-! ## Lemma A.2: the two integrals of the norm display

With `r(v) = cos²(w/4) + v² sin²(w/4)`, the norm display in the proof of Lemma A.2 uses
`(1/2)∫_{-1}^{1} dv/r(v) = κ` and `(1/2)∫_{-1}^{1} r(v)^{-3/2} dv = 1/cos²(w/4)`, the substitution
`u = (1+v)/2`, and the vanishing of the integral of the odd function `v r(v)^{-3/2}`. Here
`radius w v` is `r(v)`.
-/

/-- The substitution `u = (1+v)/2`, that is, `v = 2u - 1`: it contributes the factor `1/2` and
changes the interval from `[0,1]` to `[-1,1]`. -/
theorem chord_change_variable (f : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v in (-1 : ℝ)..1, f v := by
  simpa only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    inv_eq_one_div, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1) f two_ne_zero 1

/-- The `r(v) = cos²(w/4) + v² sin²(w/4)` of the proof of Lemma A.2: a lower bound for
`|1 + u(e^{-iφ} - 1)|²` when `v = 2u - 1` and `|φ| ≤ w/2`. -/
def radius (w v : ℝ) : ℝ := Real.cos (w / 4) ^ 2 + v ^ 2 * Real.sin (w / 4) ^ 2

/-- `r(v) > 0` for every real `v`, also at width `0`. -/
theorem radius_pos {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    0 < radius w v := by
  have hc : 0 < Real.cos (w / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The inverse powers of `√r` are continuous, since `r` is positive. -/
theorem continuous_radius_inv_sqrt_pow {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (n : ℕ) :
    Continuous (fun v : ℝ ↦ 1 / Real.sqrt (radius w v) ^ n) :=
  continuous_const.div ((Real.continuous_sqrt.comp (by unfold radius; fun_prop)).pow n)
    (fun v ↦ pow_ne_zero _ (Real.sqrt_pos.mpr (radius_pos hw0 hw v)).ne')

/-- `(1/2)∫_{-1}^{1} dv/r(v) = κ`, used in the second and fourth lines of the norm display in the
proof of Lemma A.2. Width `0` is included. -/
theorem square_quadrature {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v) = κ w := by
  by_cases hz : w = 0
  · subst w
    norm_num [radius, κ]
  have hc : 0 < Real.cos (w / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 < Real.sin (w / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have ht : Real.tan (w / 4) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; positivity
  have he (v : ℝ) : 1 / radius w v =
      (1 / Real.cos (w / 4) ^ 2) * (1 / (1 + (Real.tan (w / 4) * v) ^ 2)) := by
    rw [radius, Real.tan_eq_sin_div_cos]
    field_simp
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ 1 / (1 + x ^ 2)) ht,
    integral_one_div_one_add_sq]
  simp only [mul_neg_one, mul_one, Real.arctan_neg, smul_eq_mul]
  rw [Real.arctan_tan (by linarith [pi_pos]) (by linarith), κ, if_neg hz,
    show w / 2 = 2 * (w / 4) by ring, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- `(1/2)∫_{-1}^{1} r(v)^{-3/2} dv = 1/cos²(w/4)`, used in the fifth line of the norm display, as
`r(±1) = 1`. The FTC uses the antiderivative `v/(cos²(w/4) √r(v))`. -/
theorem cube_quadrature {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3) =
      1 / Real.cos (w / 4) ^ 2 := by
  have hc : 0 < Real.cos (w / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hd (v : ℝ) :
      HasDerivAt (fun v ↦ v / (Real.cos (w / 4) ^ 2 * Real.sqrt (radius w v)))
        (1 / Real.sqrt (radius w v) ^ 3) v := by
    have hr := radius_pos hw0 hw v
    have hs := Real.sqrt_pos.mpr hr
    have hq := ((((hasDerivAt_id v).pow 2).mul_const (Real.sin (w / 4) ^ 2)).const_add
      (Real.cos (w / 4) ^ 2)).sqrt hr.ne'
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hq
    change HasDerivAt (fun v ↦ Real.sqrt (radius w v))
      (2 * v * Real.sin (w / 4) ^ 2 / (2 * Real.sqrt (radius w v))) v at hq
    convert (hasDerivAt_id v).div (hq.const_mul (Real.cos (w / 4) ^ 2))
      (by positivity) using 1
    simp only [id_eq]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hr.le]
    dsimp [radius]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
    ((continuous_radius_inv_sqrt_pow hw0 hw 3).intervalIntegrable _ _)]
  simp [radius, Real.cos_sq_add_sin_sq]
  ring

/-- The integral of the odd function `v r(v)^{-3/2}` over `[-1,1]` vanishes. -/
theorem cube_odd_integral (w : ℝ) :
    (∫ v : ℝ in (-1 : ℝ)..1, v / Real.sqrt (radius w v) ^ 3) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) (a := (-1 : ℝ)) (b := 1)
  simp only [radius, neg_sq, neg_div, intervalIntegral.integral_neg, neg_neg] at h
  dsimp only [radius]
  linarith

/-- The fourth line of the norm display drops the odd part `v r(v)^{-3/2}` of `(1+v) r(v)^{-3/2}`.
-/
theorem cube_weighted_integral {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3) =
      ∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3 := by
  have hcont : Continuous (fun v : ℝ ↦ 1 / Real.sqrt (radius w v) ^ 3) :=
    continuous_radius_inv_sqrt_pow hw0 hw 3
  have hoddcont : Continuous (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) := by
    simpa only [div_eq_mul_inv, one_mul] using continuous_id.mul hcont
  simp_rw [add_div]
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
    (hoddcont.intervalIntegrable _ _),
    cube_odd_integral, add_zero]

/-- The substitution `u = (1+v)/2` in the first and third lines of the norm display. -/
theorem quadrature_substitution (w : ℝ) :
    (∫ u : ℝ in (0 : ℝ)..1, 1 / radius w (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) / Real.sqrt (radius w (2 * u - 1)) ^ 3) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3 := by
  refine ⟨chord_change_variable (fun v ↦ 1 / radius w v), ?_⟩
  have h := chord_change_variable (fun v ↦ (1 + v) / Real.sqrt (radius w v) ^ 3)
  simpa only [show ∀ u : ℝ, 1 + (2 * u - 1) = 2 * u by intro u; ring] using h

/-! ## Lemma A.2: the bound `‖S_u‖² ≤ 1/r(v)`

For `0 ≤ u ≤ 1`, let `v = 2u - 1` and `r(v) = cos²(w/4) + v² sin²(w/4)`. After the constant phase
of the proof, every eigenvalue `φ` of `H(s₀)` has `|φ| ≤ w/2`, the number
`1 + u(e^{-iφ} - 1) = e^{-iφ/2}(cos(φ/2) - iv sin(φ/2))` has squared modulus
`1 - (1-v²) sin²(φ/2) ≥ r(v)`, and so `‖S_u‖² ≤ 1/r(v)`. Here `radius w v` is `r(v)`.
-/

/-- `1 + u(e^{-iφ} - 1) = e^{-iφ/2}(cos(φ/2) - iv sin(φ/2))` with `v = 2u - 1`. -/
theorem chord_factorization (φ u : ℝ) :
    1 + (u : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) - 1) =
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        ((Real.cos (φ / 2) : ℂ) - Complex.I * (2 * u - 1 : ℝ) * Real.sin (φ / 2)) := by
  have hexp (x : ℝ) : Complex.exp (-Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I (Complex.sin _),
      Complex.cos_sub_sin_I, neg_mul, neg_mul, mul_comm]
  rw [hexp φ, hexp (φ / 2)]
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (φ / 2) = φ by ring]
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (φ / 2) = φ by ring]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.one_im,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero, zero_sub]
  · rw [hc]
    linear_combination (2 * u - 1) * Real.cos_sq_add_sin_sq (φ / 2)
  · rw [hs]
    ring

/-- `|1 + u(e^{-iφ} - 1)|² = 1 - (1-v²) sin²(φ/2)` with `v = 2u - 1`. -/
theorem chord_norm_sq (φ u : ℝ) :
    ‖1 + u • (Complex.exp (-Complex.I * (φ : ℂ)) - 1)‖ ^ 2 =
      1 - (1 - (2 * u - 1) ^ 2) * Real.sin (φ / 2) ^ 2 := by
  rw [Complex.real_smul, chord_factorization, norm_mul]
  have he : -Complex.I * ((φ / 2 : ℝ) : ℂ) = ((-φ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
    mul_zero, zero_mul, sub_zero, zero_sub, one_mul, zero_add]
  linear_combination Real.cos_sq_add_sin_sq (φ / 2)

/-- `|1 + u(e^{-iφ} - 1)|² ≥ r(v)` for `|φ| ≤ w/2`, `0 ≤ u ≤ 1`, and `v = 2u - 1`. -/
theorem chord_radius_lower {w φ u : ℝ} (hw : w < 2 * π)
    (hφ : |φ| ≤ w / 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    radius w (2 * u - 1) ≤ ‖1 + u • (Complex.exp (-I * (φ : ℂ)) - 1)‖ ^ 2 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ)
    (by linarith : w / 2 ≤ π) hφ
  rw [Real.cos_abs] at hc
  have hs : Real.sin (φ / 2) ^ 2 ≤ Real.sin (w / 4) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
      show 2 * (φ / 2) = φ by ring, show 2 * (w / 4) = w / 2 by ring]
    linarith
  have hm : 0 ≤ 4 * u * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2)
  have hb := mul_le_mul_of_nonneg_left hs hm
  rw [chord_norm_sq]
  dsimp [radius]
  linear_combination hb + Real.cos_sq_add_sin_sq (w / 4)

/-- `|(1 + u(e^{-iφ} - 1))⁻¹| ≤ r(v)^{-1/2}` for `|φ| ≤ w/2`, `0 ≤ u ≤ 1`, and `v = 2u - 1`. -/
theorem scalar_resolvent_le {w φ u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hφ : |φ| ≤ w / 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(1 + u • (Complex.exp (-I * (φ : ℂ)) - 1))⁻¹‖ ≤
      1 / Real.sqrt (radius w (2 * u - 1)) := by
  have hp := Real.sqrt_pos.mpr (radius_pos hw0 hw (2 * u - 1))
  have hn : Real.sqrt (radius w (2 * u - 1)) ≤
      ‖1 + u • (Complex.exp (-I * (φ : ℂ)) - 1)‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, chord_radius_lower hw hφ hu⟩
  simpa only [norm_inv, one_div] using one_div_le_one_div_of_le hp hn

/-- For a normal `V` whose eigenvalues are `e^{-iφ}` with `|φ| ≤ w/2`: `1 + u(V - 1)` is invertible,
`‖S_u‖ ≤ r(v)^{-1/2}`, and `‖S_u‖² ≤ 1/r(v)`, with `v = 2u - 1`. -/
theorem phase_resolvent_bound {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    [IsStarNormal V] {w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hspec : ∀ z ∈ spectrum ℂ V,
      ∃ φ : ℝ, |φ| ≤ w / 2 ∧ z = Complex.exp (-I * (φ : ℂ)))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + u • (V - 1)) ∧
      ‖walkLogResolvent V u‖ ≤ 1 / Real.sqrt (radius w (2 * u - 1)) ∧
      ‖walkLogResolvent V u‖ ^ 2 ≤ 1 / radius w (2 * u - 1) := by
  have hn : ∀ z ∈ spectrum ℂ V, 1 + u • (z - 1) ≠ 0 := by
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hspec z hz
    apply chord_ne_zero (phase_mem_slitPlane ?_) hu
    have hb := abs_le.mp hφ
    constructor <;> linarith [hb.1, hb.2]
  have hi : IsUnit (1 + u • (V - 1)) := by
    rw [← cfc_chord V u]
    exact isUnit_cfc _ V (by fun_prop) inferInstance hn
  have he : cfc (fun z : ℂ ↦ (1 + u • (z - 1))⁻¹) V = walkLogResolvent V u := by
    rw [cfc_inv (p := IsStarNormal) _ V hn (by fun_prop) inferInstance, cfc_chord]
    rfl
  have hb : ‖walkLogResolvent V u‖ ≤ 1 / Real.sqrt (radius w (2 * u - 1)) := by
    rw [← he]
    apply norm_cfc_le (by positivity)
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hspec z hz
    exact scalar_resolvent_le hw0 hw hφ hu
  refine ⟨hi, hb, ?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [div_pow, one_pow, Real.sq_sqrt (radius_pos hw0 hw (2 * u - 1)).le] using hs

/-- The bound `‖S_u‖² ≤ 1/r(v)` for `V = e^{iμ} e^{-iH}`, when the spectrum of the Hermitian `H`
lies within `w/2` of `μ`. -/
theorem fixed_phase_resolvent_bound {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {μ w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwin : HasRealSpectrumIn H (Icc (μ - w / 2) (μ + w / 2)))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let V := Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H)
    IsUnit (1 + u • (V - 1)) ∧
      ‖walkLogResolvent V u‖ ≤ 1 / Real.sqrt (radius w (2 * u - 1)) ∧
      ‖walkLogResolvent V u‖ ^ 2 ≤ 1 / radius w (2 * u - 1) := by
  intro V
  have hU : IsUnitary V := phase_unitary (by
    simpa using exp_neg_I_smul_isUnitary hH 1) μ
  letI : IsStarNormal V := isStarNormal_of_mem_unitary hU
  apply phase_resolvent_bound V hw0 hw _ hu
  intro z hz
  obtain ⟨θ, hθ, rfl⟩ := phase_spectrum hH μ hwin z hz
  exact ⟨θ - μ, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩

/-! ## Lemma A.2: the norm display

By (A.3) at `s₀` and `‖S_u‖² ≤ 1/r(v)`, with `u = (1+v)/2`,
`‖H'‖ ≤ (‖W'‖/2)∫_{-1}^{1} dv/r(v) = κ ‖W'‖`, and
`‖H''‖ ≤ (‖W''‖/2)∫_{-1}^{1} dv/r(v) + (‖W'‖²/2)∫_{-1}^{1} (1+v) r(v)^{-3/2} dv`, which is
`κ ‖W''‖ + ‖W'‖²/cos²(w/4)`.
-/

/-- `‖R D R‖ ≤ ‖R‖² ‖D‖`. -/
theorem sandwich_norm_le {d : ℕ} (R D : Matrix (Fin d) (Fin d) ℂ) :
    ‖R * D * R‖ ≤ ‖R‖ ^ 2 * ‖D‖ :=
  norm_mul₃_le.trans_eq (by ring)

/-- `‖R D R D R‖ ≤ ‖R‖³ ‖D‖²`. -/
theorem double_sandwich_norm_le {d : ℕ} (R D : Matrix (Fin d) (Fin d) ℂ) :
    ‖R * D * R * D * R‖ ≤ ‖R‖ ^ 3 * ‖D‖ ^ 2 := by
  calc
    ‖R * D * R * D * R‖ ≤ ‖R * D * R‖ * ‖D‖ * ‖R‖ := norm_mul₃_le
    _ ≤ (‖R‖ * ‖D‖ * ‖R‖) * ‖D‖ * ‖R‖ := by gcongr; exact norm_mul₃_le
    _ = _ := by ring

/-- The norm display in the proof of Lemma A.2, for `V = e^{iμ} e^{-iH}` with the spectrum of `H`
within `w/2` of `μ`: `‖∫₀¹ S_u D S_u du‖ ≤ κ ‖D‖` and
`‖∫₀¹ (S_u E S_u - 2u S_u D S_u D S_u) du‖ ≤ κ ‖E‖ + ‖D‖²/cos²(w/4)`. The paper has `D = W'` and
`E = W''`. -/
theorem walkLog_integral_norm_bounds {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {μ w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwin : HasRealSpectrumIn H (Icc (μ - w / 2) (μ + w / 2)))
    (D E : Matrix (Fin d) (Fin d) ℂ) :
    let V := Complex.exp (I * (μ : ℂ)) • NormedSpace.exp (-I • H)
    ‖walkLogFirstIntegral V D‖ ≤ κ w * ‖D‖ ∧
    ‖walkLogSecondIntegral V D E‖ ≤
      κ w * ‖E‖ + ‖D‖ ^ 2 / Real.cos (w / 4) ^ 2 := by
  intro V
  let q := fun u ↦ radius w (2 * u - 1)
  let f := fun u ↦ 1 / q u
  let g := fun u ↦ (2 * u) / Real.sqrt (q u) ^ 3
  have hq : Continuous q := by dsimp [q, radius]; fun_prop
  have hf : Continuous f := continuous_const.div hq
    (fun u ↦ (radius_pos hw0 hw (2 * u - 1)).ne')
  have hg : Continuous g :=
    (by fun_prop : Continuous (fun u : ℝ ↦ 2 * u)).div (hq.sqrt.pow 3)
      (fun u ↦ pow_ne_zero _ (Real.sqrt_pos.mpr (radius_pos hw0 hw (2 * u - 1))).ne')
  have hR (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    fixed_phase_resolvent_bound hH (μ := μ) hw0 hw hwin hu
  have hfirst (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (A : Matrix (Fin d) (Fin d) ℂ) :
      ‖walkLogResolvent V u * A * walkLogResolvent V u‖ ≤ f u * ‖A‖ := by
    exact (sandwich_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right (hR u hu).2.2 (norm_nonneg _))
  have hcube (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖walkLogResolvent V u * D * walkLogResolvent V u * D * walkLogResolvent V u‖ ≤
        (1 / Real.sqrt (q u) ^ 3) * ‖D‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hR u hu).2.1 3
    rw [div_pow, one_pow] at hp
    exact (double_sandwich_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  -- The substitution `u = (1+v)/2`, with `f u = 1/r(2u-1)` and `g u = 2u r(2u-1)^{-3/2}`.
  let r := radius w
  have hsub := quadrature_substitution w
  have hsquare := square_quadrature hw0 hw
  have hodd := cube_weighted_integral hw0 hw
  have hcubeIntegral := cube_quadrature hw0 hw
  constructor
  -- Lines 1 and 2 of the norm display.
  · calc
      ‖walkLogFirstIntegral V D‖ ≤ ∫ u in (0 : ℝ)..1, f u * ‖D‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        · exact Filter.Eventually.of_forall fun u hu ↦ hfirst u ⟨hu.1.le, hu.2⟩ D
        · exact (hf.mul continuous_const).intervalIntegrable _ _
      _ = ‖D‖ / 2 * (∫ v in (-1 : ℝ)..1, 1 / r v) := by
        rw [intervalIntegral.integral_mul_const, hsub.1]
        ring
      _ = κ w * ‖D‖ := by linear_combination ‖D‖ * hsquare
  -- Lines 3, 4, and 5 of the norm display.
  · calc
      ‖walkLogSecondIntegral V D E‖ ≤
          ∫ u in (0 : ℝ)..1, (f u * ‖E‖ + g u * ‖D‖ ^ 2) := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        · apply Filter.Eventually.of_forall
          intro u hu
          have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
          have h2u : 0 ≤ 2 * u := mul_nonneg (by norm_num) hu.1.le
          apply norm_sub_le_of_le (hfirst u hu' E)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h2u]
          exact (mul_le_mul_of_nonneg_left (hcube u hu') h2u).trans_eq (by dsimp [g]; ring)
        · exact ((hf.mul continuous_const).add (hg.mul continuous_const)).intervalIntegrable _ _
      -- The substitution `u = (1+v)/2`.
      _ = ‖E‖ / 2 * (∫ v in (-1 : ℝ)..1, 1 / r v) +
          ‖D‖ ^ 2 / 2 *
            (∫ v in (-1 : ℝ)..1, (1 + v) / Real.sqrt (r v) ^ 3) := by
        rw [intervalIntegral.integral_add (f := fun u ↦ f u * ‖E‖)
          (g := fun u ↦ g u * ‖D‖ ^ 2)
          ((hf.mul continuous_const).intervalIntegrable 0 1)
          ((hg.mul continuous_const).intervalIntegrable 0 1),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hsub.1, hsub.2]
        ring
      -- Line 4: `(1/2)∫ dv/r(v) = κ`, and the odd part `v r(v)^{-3/2}` integrates to zero.
      _ = κ w * ‖E‖ +
          ‖D‖ ^ 2 / 2 * (∫ v in (-1 : ℝ)..1, 1 / Real.sqrt (r v) ^ 3) := by
        rw [hodd]
        linear_combination ‖E‖ * hsquare
      -- Line 5: `(1/2)∫ r(v)^{-3/2} dv = 1/cos²(w/4)`.
      _ = κ w * ‖E‖ + ‖D‖ ^ 2 / Real.cos (w / 4) ^ 2 := by
        linear_combination ‖D‖ ^ 2 * hcubeIntegral

end RoundedClocks.WalkLog
