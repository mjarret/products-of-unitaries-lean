/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import Mathlib
public import RoundedClocks.Definitions

/-!
# Results cited by the paper

Each declaration is a proposition, not an axiom. A theorem of the paper that uses a cited result
takes the corresponding proposition as an explicit hypothesis. Statements about Banach spaces are
specialized to finite-dimensional complex matrices when that is all the paper uses.

* Dieudonné, *Foundations of Modern Analysis*: `Dieudonne_7_6_1`, `Dieudonne_8_11_2`,
  `Dieudonne_10_5_4`, and
  `Dieudonne_10_6_3`.
* Bhatia, *Matrix Analysis*: `Bhatia_Corollary_III_2_6`, `Bhatia_Proposition_VI_3_5`,
  `Bhatia_Exercise_VII_1_11`, `Bhatia_Theorem_VII_3_1`, and `Bhatia_Example_X_4_2_v`.
* Higham, *Functions of Matrices*: `Higham_Theorem_11_1`.
* NIST Digital Library of Mathematical Functions: `DLMF_4_22_3` and `DLMF_4_22_5`.

The termwise differentiation used from Dieudonné (8.6.4) is proved from Mathlib. The fundamental
theorem used from Section 8.7 is proved from Mathlib together
with regulated integrability, which uses Dieudonné (7.6.1).

`DerivativeOffCountable`, `SolvesLinearMatrixODE`, and `IsDecreasingEigenvalueList` define the
terms of the sources' statements.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology Real
open Set Filter
open Complex (I)

noncomputable section

namespace RoundedClocks

attribute [local instance] matrixCStarAlgebra

/-- `f` has derivative `g t` on `[a,b]` outside a countable set of points. -/
def DerivativeOffCountable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (a b : ℝ) : Prop :=
  ∃ D : Set ℝ, D.Countable ∧
    ∀ t ∈ Icc a b, t ∉ D → HasDerivWithinAt f (g t) (Icc a b) t

/-- `u` solves `u' = A u + B` on `[a,b]` with initial value `u t₀ = X₀`. -/
def SolvesLinearMatrixODE {d : ℕ}
    (A B : ℝ → Matrix (Fin d) (Fin d) ℂ) (X₀ : Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ → Matrix (Fin d) (Fin d) ℂ) (t₀ a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ u t₀ = X₀ ∧
    DerivativeOffCountable u (fun t ↦ A t * u t + B t) a b

/-- Dieudonné, *Foundations of Modern Analysis* (Academic Press, 1960), (7.6.1).

Source statement, quoted verbatim: “In order that a mapping `f` of a compact interval
`I = [a,b]` into `F` be regulated, a necessary and sufficient condition is that `f` be the limit
of a uniformly convergent sequence of step-functions.”

The proposition below is the direction used by the paper, specialized to matrix-valued functions:
one sufficiently close step-function is extracted from the uniformly convergent sequence. The
paper uses it to choose the checkpoints in Lemma 3.4 and to obtain standard consequences of
regulatedness in Section 2. -/
def Dieudonne_7_6_1 : Prop :=
  ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (a b ε : ℝ),
    a ≤ b → IsRegulated H a b → 0 < ε →
      ∃ G, IsPiecewiseConstant G a b ∧ ∀ t ∈ Icc a b, ‖H t - G t‖ < ε

/-- Dieudonné, *Foundations of Modern Analysis* (Academic Press, 1960), (8.11.2), p. 177.

Source statement, quoted verbatim: “(8.11.2) (Leibniz’s rule) With the same assumptions as in
(8.11.1), suppose in addition that the partial derivative D₂f with respect to the second
variable exists and is continuous in I × A. Then g is continuously differentiable in A, and
Dg(z) = ∫_α^β D₂f(ξ,z) dξ (observe that both sides of that formula are in ℒ(E; F)).”
The assumptions of (8.11.1) are: “Let I = [α, β] ⊂ ℝ be a compact interval, E, F real Banach
spaces, f a continuous mapping of I × A into F (A open subset of E). Then
g(z) = ∫_α^β f(ξ,z) dξ is continuous in A.”

Below E = ℝ and F is the space of complex matrices with the operator norm. The parameter is
the first argument: `F x t = f(t,x)`. A real linear derivative is identified with its value at
1. The paper uses the rule when differentiating twice in Lemma A.2. Here it applies in the
interior of each parameter interval; continuity gives the one-sided endpoint derivatives. -/
def Dieudonne_8_11_2 : Prop :=
  ∀ (d : ℕ) (F F' : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) (A : Set ℝ),
    a ≤ b → IsOpen A → ContinuousOn (Function.uncurry F) (A ×ˢ Icc a b) →
    ContinuousOn (Function.uncurry F') (A ×ˢ Icc a b) →
    (∀ x ∈ A, ∀ t ∈ Icc a b, HasDerivAt (fun y ↦ F y t) (F' x t) x) →
      ContDiffOn ℝ 1 (fun x ↦ ∫ t in a..b, F x t) A ∧
      ∀ x ∈ A, HasDerivAt (fun y ↦ ∫ t in a..b, F y t) (∫ t in a..b, F' x t) x

/-- Dieudonné, *Foundations of Modern Analysis* (Academic Press, 1960), (10.5.4).

Source statement, quoted verbatim: “The uniqueness result (10.5.2) holds likewise (when `K = ℝ`)
under the only assumption that `f` is locally lipschitzian (10.4.6) in `I × H`, when one takes for
`J` an interval having `t₀` as origin or extremity, and one only requires that the relations
`u'(t)=f(t,u(t))`, `v'(t)=f(t,v(t))` hold in the complement of an at most denumerable subset of
`J`.”

The matrix-linear specialization below is the uniqueness statement used for evolutions in
Section 2: `f(t,x) = A(t)x + B(t)` with `A` and `B` regulated is locally lipschitzian in the
sense of (10.4.6) (`A` regulated is bounded), and
`J = [a,b]` has `t₀ = a` as origin. -/
def Dieudonne_10_5_4 : Prop :=
  ∀ (d : ℕ) (A B : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (X₀ : Matrix (Fin d) (Fin d) ℂ) (u v : ℝ → Matrix (Fin d) (Fin d) ℂ) (a b : ℝ),
    a ≤ b → IsRegulated A a b → IsRegulated B a b →
    SolvesLinearMatrixODE A B X₀ u a a b → SolvesLinearMatrixODE A B X₀ v a a b →
      EqOn u v (Icc a b)

/-- Dieudonné, *Foundations of Modern Analysis* (Academic Press, 1960), (10.6.3).

Source statement, quoted verbatim: “Let `I ⊂ K` be an open ball of center `t₀`. Suppose `A` and
`b` are regulated in `I` if `K = ℝ`, analytic in `I` if `K = ℂ`. Then, for every `x₀ ∈ E`, there
exists a unique solution `u` of (10.6.2), defined in `I` and such that `u(t₀)=x₀`.” Here (10.6.2)
is the linear equation `x' = A(t)·x + b(t)`. For an initial point other than the center, (10.6.4)
continues: “The assumptions being the same as in (10.6.3), for every `s ∈ I` and every `x₀ ∈ E`,
there is a unique solution `u` of (10.6.2) defined in `I` and such that `u(s) = x₀`.”

Remark (10.4.6), quoted verbatim: “The proof of (10.4.5) shows that the result is still valid
when `K = ℝ` and when `f` satisfies the following weaker hypotheses: (a) for every continuous
mapping `t ↦ w(t)` of `I` into `H`, `t ↦ f(t,w(t))` is a regulated function in `I` (Section 7.6);
(b) for any point `(t,x) ∈ I × H`, there is a ball `J` of center `t` in `I` and a ball `B` of
center `x` in `H` such that `f` is bounded in `J × B`, and there exists a constant `k` (depending
on `J` and `B`) such that `‖f(s,y₁)-f(s,y₂)‖ ≤ k‖y₁-y₂‖` for `s ∈ J`, `y₁,y₂ ∈ B`. Such a function
`f` is said to be locally lipschitzian in `I × H`; equation (10.4.2) is then to be understood as
holding only in the complement of an at most denumerable subset of `J`. This last remark also
enables one to replace the open intervals `I` and `J` by any kind of interval in `ℝ`.”

The proposition below is (10.6.3) and (10.6.4) in the regulated real case that (10.4.6) allows, on
a compact interval `[a,b]` with the initial point `t₀ ∈ [a,b]`. The space `E` is the space of
matrices, on which `A(t)` acts by left multiplication, `x ↦ A(t) x`. The paper uses the proposition
with `t₀ = a` to construct the evolution `U`. -/
def Dieudonne_10_6_3 : Prop :=
  ∀ (d : ℕ) (A B : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (X₀ : Matrix (Fin d) (Fin d) ℂ) (a b t₀ : ℝ),
    a < b → t₀ ∈ Icc a b → IsRegulated A a b → IsRegulated B a b →
      ∃ u, SolvesLinearMatrixODE A B X₀ u t₀ a b ∧
        ∀ v, SolvesLinearMatrixODE A B X₀ v t₀ a b → EqOn u v (Icc a b)

/-- `e` lists the eigenvalues of the Hermitian matrix `A`, with multiplicity, in decreasing
order. This is source vocabulary for Bhatia, Corollary III.2.6. -/
def IsDecreasingEigenvalueList {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (e : Fin d → ℝ) : Prop :=
  Antitone e ∧ A.charpoly.roots = Finset.univ.val.map fun j ↦ (e j : ℂ)

/-- Bhatia, *Matrix Analysis* (Springer, 1997), Corollary III.2.6, p. 63.

Source statement, quoted verbatim: “Corollary III.2.6 (Weyl's Perturbation Theorem) Let `A` and `B`
be Hermitian matrices. Then `max_j |λ_j↓(A) - λ_j↓(B)| ≤ ‖A - B‖`.” Here `λ_j↓` lists the
eigenvalues in decreasing order and `‖·‖` is the operator norm. The paper uses it for endpoint
truncation and gap-adapted schedules. -/
def Bhatia_Corollary_III_2_6 : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (eA eB : Fin d → ℝ),
    IsHermitian A → IsHermitian B → IsDecreasingEigenvalueList A eA →
    IsDecreasingEigenvalueList B eB → ∀ j, |eA j - eB j| ≤ ‖A - B‖

/-- Bhatia, *Matrix Analysis* (Springer, 1997), Proposition VI.3.5, p. 161.

Source statement, quoted verbatim: “Let A and B be normal matrices, and let ε = ‖A - B‖.
If any disk D̄(a, ρ) contains k eigenvalues of A, then the disk D̄(a, ρ + ε) contains at least
k eigenvalues of B.”

Below A and B are Hermitian matrices with the operator norm, so the disk meets the real axis
in the interval [l,u], with center (l+u)/2 and radius (u-l)/2. Eigenvalues are counted with
multiplicity, the dimension of the corresponding spectral subspace, expressed as the rank of
its spectral projector.
Remark 3.8 counts eigenvalues near `I_s` from `H(s)` to `H^(k)(s)` and back to establish
equal rank. -/
def Bhatia_Proposition_VI_3_5 : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (l u : ℝ),
    IsHermitian A → IsHermitian B → l ≤ u →
      (spectralProjector A ((fun x : ℝ ↦ (x : ℂ)) '' Icc l u)).rank ≤
      (spectralProjector B ((fun x : ℝ ↦ (x : ℂ)) ''
        Icc (l - ‖A - B‖) (u + ‖A - B‖))).rank

/-- Bhatia, *Matrix Analysis* (Springer, 1997), Exercise VII.1.11, p. 201, with the remark that
follows it on p. 202.

Source statements, quoted verbatim: “Exercise VII.1.11 Let `𝓔, 𝓕` and `E, F` be as above [subspaces
of `ℂⁿ` of the same dimension and the orthogonal projections with ranges `𝓔, 𝓕`]. Then the nonzero
singular values of `E - F` are the nonzero singular values of `E⊥F`, each counted twice” and “It is
natural to define the distance between the spaces `𝓔` and `𝓕` as `‖E - F‖`. In view of Exercise
VII.1.11, this is also the number `‖E⊥F‖`.” Below, `E = Q` and `F = P`. The paper uses it for the
original and truncated endpoint projectors. -/
def Bhatia_Exercise_VII_1_11 : Prop :=
  ∀ (d : ℕ) (P Q : Matrix (Fin d) (Fin d) ℂ),
    IsOrthogonalProjector P → IsOrthogonalProjector Q → HasEqualRank P Q →
      ‖P - Q‖ = ‖(1 - Q) * P‖

/-- Bhatia, *Matrix Analysis* (Springer, 1997), Theorem VII.3.1, p. 211.

Source statement, quoted verbatim: “Let `A`, `B` be normal operators. Let `S₁` and `S₂` be two
subsets of the complex plane that are separated by either an annulus of width `δ` or a strip of
width `δ`. Let `E = P_A(S₁)`, `F = P_B(S₂)`. Then, for every unitarily invariant norm,
`|||EF||| ≤ (1/δ)|||E(A - B)F||| ≤ (1/δ)|||A - B|||`.”

Below: Hermitian matrices, the operator norm, `S₁ = [α,β]`, and `S₂ = ℝ ∖ (α-δ, β+δ)` (Bhatia's
Davis–Kahan special case, p. 212). The set `S₁` lies in the closed disc with diameter `[α,β]`, and
`S₂` lies outside the concentric open disc whose radius is larger by `δ`, so an annulus of width
`δ` separates them. `P` is the spectral projector of `A` for `S`, all of whose eigenvalues lie in
`[α,β]`, and `1 - Q` is that of `B` for the eigenvalues outside `S'`, all of which lie outside
`(α-δ, β+δ)`; since `P ≤ E` and `1 - Q ≤ F`, `‖(1-Q)P‖ ≤ ‖EF‖`. This special case is the
Davis–Kahan `sin Θ` theorem (Davis and Kahan, *SIAM J. Numer. Anal.* 7 (1970), 1–46). The paper
uses it for the endpoint projectors in Remark 3.8. -/
def Bhatia_Theorem_VII_3_1 : Prop :=
  ∀ (d : ℕ) (A B P Q : Matrix (Fin d) (Fin d) ℂ) (S S' : Set ℂ) (δ : ℝ),
    IsHermitian A → IsHermitian B → IsSpectralProjector P A S →
    IsSpectralProjector Q B S' → 0 < δ → ∀ α β : ℝ,
    (∀ x ∈ spectrum ℂ A ∩ S, α ≤ x.re ∧ x.re ≤ β) →
    (∀ y ∈ spectrum ℂ B \ S', y.re ≤ α - δ ∨ β + δ ≤ y.re) →
      ‖(1 - Q) * P‖ ≤ ‖A - B‖ / δ

/-- Bhatia, *Matrix Analysis* (Springer, 1997), Example X.4.2(v), p. 311.

Source statement, quoted verbatim: “Let f(A) = eᴬ. Use the formula
 eᴬ⁺ᴮ - eᴬ = ∫₀¹ e⁽¹⁻ᵗ⁾ᴬ B eᵗ⁽ᴬ⁺ᴮ⁾ dt
(called Dyson's expansion) to show that Df(A)(B) = ∫₀¹ e⁽¹⁻ᵗ⁾ᴬ B eᵗᴬ dt.”

Below the real Fréchet derivative acts on complex matrices with the operator norm. The paper uses
this formula in the proof of Lemma A.3(ii); Mathlib's chain rule gives the derivative along Ω. -/
def Bhatia_Example_X_4_2_v : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
    ∃ L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ,
      HasFDerivAt NormedSpace.exp L A ∧ ∀ B,
        L B = ∫ t in (0 : ℝ)..1,
          NormedSpace.exp ((1 - t) • A) * B * NormedSpace.exp (t • A)

/-- N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 11.1.

Source statement as quoted by Zhang and Xiang, arXiv:2111.08914, Theorem 2
(https://arxiv.org/abs/2111.08914), attributed there to Higham, Theorem 11.1:
“For A ∈ ℂ^{n×n} with no eigenvalues on ℝ⁻,
log(A) = ∫_0^1 (A − I)[t(A − I) + I]^{−1} dt.” Here ℝ⁻ includes zero.

The specialization below uses unitary matrices and the principal logarithm `cfc Complex.log A`.
For the library's Hermitian logarithm `H`, `A = exp (-i H)` and `spec H ⊆ (-π,π)`, this
principal logarithm is `-i H`, so `H = i log(A)`. When `spec H ⊆ (μ-π, μ+π)`,
`H = μ I + i log(exp (i μ) A)`. Lemma A.2 uses this integral before differentiating twice. -/
def Higham_Theorem_11_1 : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
    IsUnitary A → spectrum ℂ A ⊆ Complex.slitPlane →
      cfc Complex.log A = ∫ t : ℝ in (0 : ℝ)..1,
        (A - 1) * Ring.inverse (1 + t • (A - 1))

/-- NIST Digital Library of Mathematical Functions, §4.22, equation 4.22.3.

Source statement, quoted verbatim:
`cot z = 1/z + 2z ∑_{n=1}^∞ 1/(z²-n²π²)`.

The paper substitutes `z=x/2` to obtain the positive
partial-fraction series for `𝒩(x)`. -/
def DLMF_4_22_3 : Prop :=
  ∀ z : ℂ, (∀ n : ℤ, z ≠ n * (π : ℂ)) →
    Complex.cot z = 1 / z + 2 * z *
      ∑' n : ℕ, 1 / (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2 * (π : ℂ) ^ 2)

/-- NIST Digital Library of Mathematical Functions, §4.22, equation 4.22.5.

Source statement, quoted verbatim:
`csc z = 1/z + 2z ∑_{n=1}^∞ (-1)^n/(z²-n²π²)`.

The paper substitutes `z=x/2` to obtain the alternating partial-fraction series used in the proof
of Lemma A.1. -/
def DLMF_4_22_5 : Prop :=
  ∀ z : ℂ, (∀ n : ℤ, z ≠ n * (π : ℂ)) →
    (Complex.sin z)⁻¹ = 1 / z + 2 * z *
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) /
        (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2 * (π : ℂ) ^ 2)

end RoundedClocks
