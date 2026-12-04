/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocks.Definitions

/-! # Fact B.2: the constants as the free arc closes

With `ϑ = 2π - w`, `sin(w/2) = sin(ϑ/2)` and `cos(w/4) = sin(ϑ/4)`. So, as `ϑ → 0`, `ϑ κ → 2π`,
`ϑ c₀ → 1/(2π)`, `ϑ 𝒩(w) → 1/(2π)`, `ϑ² 𝒩'(w) → 1/(2π)`, and `ϑ/cos(w/4) → 4`. Multiplying these
limits gives `c₀κ ~ (1/24 + 𝒩(w))κ ~ ϑ⁻²` and `c₂ ~ (8/π + 5π/2 + 2) ϑ⁻³`.
-/

@[expose] public section

open scoped Topology Real Asymptotics
open Set Filter

noncomputable section

namespace RoundedClocks

/-- `sin(w/2) = sin(ϑ/2)`, `cos(w/2) = -cos(ϑ/2)`, and `cos(w/4) = sin(ϑ/4)` for `w = 2π - ϑ`. -/
private theorem free_arc_reflections (ϑ : ℝ) :
    Real.sin ((2 * π - ϑ) / 2) = Real.sin (ϑ / 2) ∧
      Real.cos ((2 * π - ϑ) / 2) = -Real.cos (ϑ / 2) ∧
      Real.cos ((2 * π - ϑ) / 4) = Real.sin (ϑ / 4) := by
  rw [show (2 * π - ϑ) / 2 = π - ϑ / 2 by ring,
    show (2 * π - ϑ) / 4 = π / 2 - ϑ / 4 by ring,
    Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_two_sub]
  exact ⟨rfl, rfl, rfl⟩

/-- Differentiating (4.4): `𝒩'(x) = -2/x³ + cot(x/2)/(2x²) + 1/(4x sin²(x/2))` for `0 < x < 2π`. -/
theorem deriv_𝒩_closed {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    deriv 𝒩 x = -2 / x ^ 3 + Real.cot (x / 2) / (2 * x ^ 2) +
      1 / (4 * x * Real.sin (x / 2) ^ 2) := by
  let f : ℝ → ℝ := fun y ↦
    (1 - (y / 2) * (Real.cos (y / 2) / Real.sin (y / 2))) / y ^ 2
  have hxne : x ≠ 0 := hx0.ne'
  have hsin : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he : 𝒩 =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_ne_nhds hxne] with y hy
    simp only [𝒩, if_neg hy, Real.cot_eq_cos_div_sin, f]
  have hh := (hasDerivAt_id x).div_const 2
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub
    (hh.mul (hh.cos.div hh.sin hsin))).div
      ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hxne)
  have hd' : HasDerivAt f
      (-2 / x ^ 3 + Real.cot (x / 2) / (2 * x ^ 2) +
        1 / (4 * x * Real.sin (x / 2) ^ 2)) x := by
    convert hd using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq,
      Real.cot_eq_cos_div_sin]
    norm_num
    field_simp
    linear_combination (-4 * x ^ 2) * Real.sin_sq_add_cos_sq (x / 2)
  exact (he.hasDerivAt_iff.mpr hd').deriv

/-- A continuous expression in `ϑ` gives the right-hand limit of any formula equal to it on
`0 < ϑ < π`. -/
private theorem free_arc_limit {f g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (he : ∀ ϑ ∈ Ioo 0 π, f ϑ = g ϑ) : Tendsto f (𝓝[>] 0) (𝓝 (g 0)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ϑ hϑ
  exact (he ϑ hϑ).symm

/-- The reflected sine is `ϑ/2 sinc(ϑ/2)` and `2π-ϑ` is positive on `0 < ϑ < π`. -/
private theorem free_arc_sinc {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) :
    0 < 2 * π - ϑ ∧ Real.sin ((2 * π - ϑ) / 2) = ϑ / 2 * Real.sinc (ϑ / 2) := by
  refine ⟨by linarith [hϑ.2, Real.pi_pos], ?_⟩
  rw [(free_arc_reflections ϑ).1, Real.sinc_of_ne_zero (div_ne_zero hϑ.1.ne' two_ne_zero)]
  field_simp [hϑ.1.ne']

/-- The limits in the first two sentences of the proof of Fact B.2, as `ϑ → 0` from above with
`w = 2π - ϑ`: `ϑ κ → 2π`, `ϑ c₀ → 1/(2π)`, `ϑ 𝒩(w) → 1/(2π)`, and `ϑ² 𝒩'(w) → 1/(2π)`. -/
theorem free_arc_edge_limits :
    Tendsto (fun ϑ ↦ ϑ * κ (2 * π - ϑ)) (𝓝[>] 0) (𝓝 (2 * π)) ∧
    Tendsto (fun ϑ ↦ ϑ * c₀ (2 * π - ϑ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun ϑ ↦ ϑ * 𝒩 (2 * π - ϑ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun ϑ ↦ ϑ ^ 2 * deriv 𝒩 (2 * π - ϑ))
      (𝓝[>] 0) (𝓝 (1 / (2 * π))) := by
  have hκ := free_arc_limit (f := fun ϑ ↦ ϑ * κ (2 * π - ϑ))
    (g := fun ϑ ↦ (2 * π - ϑ) / Real.sinc (ϑ / 2))
    (by fun_prop (disch := norm_num [Real.pi_ne_zero])) (by
      intro ϑ hϑ
      dsimp only
      rw [κ, if_neg (free_arc_sinc hϑ).1.ne', (free_arc_sinc hϑ).2]
      field_simp [hϑ.1.ne'])
  have hc₀ := free_arc_limit (f := fun ϑ ↦ ϑ * c₀ (2 * π - ϑ))
    (g := fun ϑ ↦ 1 / ((2 * π - ϑ) * Real.sinc (ϑ / 2)) - ϑ / (2 * π - ϑ) ^ 2)
    (by fun_prop (disch := norm_num [Real.pi_ne_zero])) (by
      intro ϑ hϑ
      dsimp only
      rw [c₀, if_neg (free_arc_sinc hϑ).1.ne', (free_arc_sinc hϑ).2]
      field_simp [hϑ.1.ne'])
  have hN := free_arc_limit (f := fun ϑ ↦ ϑ * 𝒩 (2 * π - ϑ))
    (g := fun ϑ ↦ ϑ / (2 * π - ϑ) ^ 2 +
      Real.cos (ϑ / 2) / (Real.sinc (ϑ / 2) * (2 * π - ϑ)))
    (by fun_prop (disch := norm_num [Real.pi_ne_zero])) (by
      intro ϑ hϑ
      dsimp only
      rw [𝒩, if_neg (free_arc_sinc hϑ).1.ne', Real.cot_eq_cos_div_sin,
        (free_arc_sinc hϑ).2, (free_arc_reflections ϑ).2.1]
      generalize Real.sinc (ϑ / 2) = σ
      generalize Real.cos (ϑ / 2) = γ
      field_simp [hϑ.1.ne']
      ring)
  have hN' := free_arc_limit (f := fun ϑ ↦ ϑ ^ 2 * deriv 𝒩 (2 * π - ϑ))
    (g := fun ϑ ↦ -2 * ϑ ^ 2 / (2 * π - ϑ) ^ 3 -
      ϑ * Real.cos (ϑ / 2) / ((2 * π - ϑ) ^ 2 * Real.sinc (ϑ / 2)) +
      1 / ((2 * π - ϑ) * Real.sinc (ϑ / 2) ^ 2))
    (by fun_prop (disch := norm_num [Real.pi_ne_zero])) (by
      intro ϑ hϑ
      dsimp only
      rw [deriv_𝒩_closed (free_arc_sinc hϑ).1 (by linarith [hϑ.1]),
        Real.cot_eq_cos_div_sin, (free_arc_sinc hϑ).2, (free_arc_reflections ϑ).2.1]
      generalize Real.sinc (ϑ / 2) = σ
      generalize Real.cos (ϑ / 2) = γ
      field_simp [hϑ.1.ne']
      ring)
  simpa using And.intro hκ (And.intro hc₀ (And.intro hN hN'))

/-- `ϑ/cos(w/4) → 4`, as `cos(w/4) = sin(ϑ/4) ~ ϑ/4`. -/
theorem tendsto_free_arc_div_cos :
    Tendsto (fun ϑ : ℝ ↦ ϑ / Real.cos ((2 * π - ϑ) / 4))
      (𝓝[>] 0) (𝓝 4) := by
  have h := free_arc_limit (f := fun ϑ ↦ ϑ / Real.cos ((2 * π - ϑ) / 4))
    (g := fun ϑ ↦ 4 / Real.sinc (ϑ / 4)) (by fun_prop (disch := norm_num)) (by
      intro ϑ hϑ
      dsimp only
      rw [(free_arc_reflections ϑ).2.2,
        Real.sinc_of_ne_zero (div_ne_zero hϑ.1.ne' four_ne_zero)]
      field_simp [hϑ.1.ne'])
  simpa using h

/-- The three asymptotic equivalences of Fact B.2. -/
theorem free_arc_equivalents :
    (fun ϑ ↦ c₀ (2 * π - ϑ) * κ (2 * π - ϑ)) ~[𝓝[>] 0]
      (fun ϑ ↦ 1 / ϑ ^ 2) ∧
    (fun ϑ ↦ (1 / 24 + 𝒩 (2 * π - ϑ)) * κ (2 * π - ϑ)) ~[𝓝[>] 0]
      (fun ϑ ↦ 1 / ϑ ^ 2) ∧
    (fun ϑ ↦ c₂ (2 * π - ϑ)) ~[𝓝[>] 0]
      (fun ϑ ↦ (8 / π + 5 * π / 2 + 2) / ϑ ^ 3) := by
  have convert_limit (f : ℝ → ℝ) (p : ℕ) (c : ℝ) (hc : c ≠ 0)
      (h : Tendsto (fun ϑ ↦ f ϑ * ϑ ^ p) (𝓝[>] 0) (𝓝 c)) :
      f ~[𝓝[>] 0] (fun ϑ ↦ c / ϑ ^ p) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have hh := h.div_const c
    rw [div_self hc] at hh
    simpa only [Pi.div_def, div_div_eq_mul_div] using hh
  obtain ⟨hκ, hc0, hN, hN'⟩ := free_arc_edge_limits
  have hid : Tendsto (fun ϑ : ℝ ↦ ϑ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc1 : Tendsto (fun ϑ ↦ ϑ * c₁ (2 * π - ϑ))
      (𝓝[>] 0) (𝓝 (1 / (8 * π))) := by
    have h := (hc0.div_const 4).add (hid.div_const 64)
    rw [zero_div, add_zero] at h
    rw [show 1 / (2 * π) / 4 = 1 / (8 * π) by ring] at h
    convert h using 1
    exact funext fun ϑ ↦ by simp only [c₁]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h := hc0.mul hκ
    rw [show 1 / (2 * π) * (2 * π) = 1 by field_simp] at h
    apply convert_limit _ 2 1 one_ne_zero
    convert h using 1
    exact funext fun ϑ ↦ by ring
  · have h := ((hid.div_const 24).add hN).mul hκ
    rw [zero_div, zero_add, show 1 / (2 * π) * (2 * π) = 1 by field_simp] at h
    apply convert_limit _ 2 1 one_ne_zero
    convert h using 1
    exact funext fun ϑ ↦ by ring
  · have hcos := tendsto_free_arc_div_cos
    -- The four terms of `c₂`, each multiplied by `ϑ³`:
    -- `(1/24 + 𝒩)/cos²(w/4) → 8/π`, `c₁κ² → π/2`, `2𝒩'κ → 2`, and `(𝒩 - 𝒩(0))κ² → 2π`.
    have h1 := ((hid.div_const 24).add hN).mul (hcos.pow 2)
    have h2 := hc1.mul (hκ.pow 2)
    have h3 := (hN'.const_mul 2).mul hκ
    have h4 := (hN.sub (hid.mul_const (𝒩 0))).mul (hκ.pow 2)
    have h := ((h1.add h2).add h3).add h4
    rw [show (0 / 24 + 1 / (2 * π)) * 4 ^ 2 +
        1 / (8 * π) * (2 * π) ^ 2 +
        2 * (1 / (2 * π)) * (2 * π) +
        (1 / (2 * π) - 0 * 𝒩 0) * (2 * π) ^ 2 =
        8 / π + 5 * π / 2 + 2 by field_simp; ring] at h
    apply convert_limit _ 3 _ (by positivity)
    convert h using 1
    exact funext fun ϑ ↦ by simp only [c₂]; ring

/-- Every coefficient of `ℰ̃_w(W)` is `O(ϑ⁻³)`. -/
theorem free_arc_isBigO :
    (fun ϑ ↦ c₀ (2 * π - ϑ) * κ (2 * π - ϑ)) =O[𝓝[>] 0]
      (fun ϑ ↦ 1 / ϑ ^ 3) ∧
    (fun ϑ ↦ (1 / 24 + 𝒩 (2 * π - ϑ)) * κ (2 * π - ϑ)) =O[𝓝[>] 0]
      (fun ϑ ↦ 1 / ϑ ^ 3) ∧
    (fun ϑ ↦ c₂ (2 * π - ϑ)) =O[𝓝[>] 0] (fun ϑ ↦ 1 / ϑ ^ 3) := by
  have hpow : (fun ϑ : ℝ ↦ 1 / ϑ ^ 2) =O[𝓝[>] 0] (fun ϑ ↦ 1 / ϑ ^ 3) := by
    simpa only [one_div] using
      ((Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 2) (n := 3) (by decide)).isBigO.mono
        nhdsWithin_le_nhds).inv_rev (Filter.Eventually.of_forall (by simp))
  obtain ⟨h1, h2, h3⟩ := free_arc_equivalents
  refine ⟨h1.isBigO.trans hpow, h2.isBigO.trans hpow, ?_⟩
  simpa only [div_eq_mul_inv, one_mul] using h3.isBigO.of_const_mul_right

end RoundedClocks
