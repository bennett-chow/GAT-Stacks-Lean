/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! # Derivatives of a projection and the energy of projected sections

Source: `/foundations/connection-laplacian/equality.html`, "Recovering the connection from
equality": section `#converse` with its fold-out `#square`, and section `#real` with its
fold-out `#blocks`.

Let `P` be a smooth family of orthogonal projections of rank `r` in a trivial bundle of
rank `k`, and let `𝓛` be the nonnegative scalar operator acting entry by entry. The page
differentiates `P² = P` once and twice and reads off the energy of the sections
`s_w = √(k/r) P w`. This file proves the algebra of those steps, over any ring (for the
pointwise identities) and in any normed `ℝ`-algebra (for the two derivatives).

* `offDiagonal_of_idempotent`: if `P² = P` and `D = DP + PD`, then `PDP = 0`,
  `(1 - P)D(1 - P) = 0` and `D = PD(1 - P) + (1 - P)DP`: each derivative interchanges
  image and kernel.
* `derivative_of_idempotent`, `secondDerivative_of_idempotent`: along a curve of idempotents
  in a normed `ℝ`-algebra, `P' = P'P + PP'` and `P'' = P''P + 2P'P' + PP''`.
* `laplacian_identity`: with `𝓛P = -∑ᵢ Sᵢ + T`, where `Sᵢ` are the second derivatives in
  directions `i` and `T` is a first-order (drift) term with `T = TP + PT`,
  `(𝓛P)P + P(𝓛P) - 𝓛P = 2 ∑ᵢ DᵢDᵢ`. For self-adjoint `P` each `Dᵢ` is self-adjoint, so
  `∑ᵢ DᵢDᵢ` is the page's `(dP)*dP`.
* `spectral_value`: if `𝓛P = λ(P - (r/k)I)`, the left side equals
  `λ((1 - 2r/k)P + (r/k)I)`.
* `compression`, `kernel_energy`: `(1 - P)(∑ DᵢDᵢ)(1 - P) = ∑ DᵢPDᵢ`, hence
  `∑ DᵢPDᵢ = (λr/(2k))(I - P)`, the page's `(dP)*P dP`. For self-adjoint `P` and `Dᵢ`,
  `DᵢPDᵢ = Bᵢ*Bᵢ` with `Bᵢ = PDᵢ(I - P)`; it acts on the kernel of `P`, vanishes on the
  image, and measures the derivative retained by the projection connection.
* `normalization`, `converse_quotient`: for `r ≥ 1`, `k = r + 1`, an eigenvalue `λ ≠ 0`
  and any linear "average" `A` that kills `𝓛P` (for the page, `A = ∫ · dν`):
  `A P = (r/k) A I`, `A(I - P) = (1/k) A I`, `(k/r) A P = A I`, and
  `(k/r) A(∑ DᵢPDᵢ) = (λ/(2k)) A I`. Applying `A` gives `λ(AP - (r/k)AI) = 0`, so `λ ≠ 0` is
  needed: at `λ = 0` a constant rank-one `P` on `ℝ²` with `A` the identity has `A(𝓛P) = 0`
  but `P ≠ I/2`. To read `(k/r) A P = A I` as isometry of the sections and the last identity
  as the quotient `λ/(2k)`, take `A` normalized, `A I = I` (normalized integration).
* `rankOne_blocks`, `real_first_block`: over `ℝ`, with `I - P = uuᵀ`, `|u| = 1` and a
  derivative `v = du ⊥ u`, the derivative of `P` is `D = -(vuᵀ + uvᵀ)`, and
  `DPD = |v|² uuᵀ`, `DD = vvᵀ + |v|² uuᵀ`; the block of the identity on `u^⊥` gives
  `∑ᵢ vᵢvᵢᵀ = (λ/(2k))P` for `k = r + 1`.

The square `r - |M|² = ∫(r - rank L) dν + ∫|P - LM|² dν` used in `#projection` is the site's
`frame_projection_square` (`FrameSpectrum.lean`) and is not restated here. Not proved here:
the analytic parts (smoothness, the min–max argument, `∫ 𝓛P dν = 0`, which is taken as the
hypothesis on `A`), the forward direction of the theorem, the mixed-block equation
`𝓛u = (rλ/(2k))u`, and the nonorientability conclusion.
-/

namespace RicciFlow.Geometry.ProjectionDerivatives

open Matrix

/-- **Derivatives of a projection are off-diagonal.** Let `P` be idempotent (`P * P = P`) and
let `D` satisfy the differentiated identity `D = D * P + P * D` (this is what `P'` satisfies
when `P² = P` along a curve, see `derivative_of_idempotent`). Then `D` maps the image of `P`
into its kernel and the kernel into the image: `P D P = 0`, `(1 - P) D (1 - P) = 0`, and
`D = P D (1 - P) + (1 - P) D P`. Idempotence is used to collapse `P * P`; without it the claim
fails (`P = ½`, `D = 1`). -/
theorem offDiagonal_of_idempotent {R : Type*} [Ring R] {P D : R} (hP : P * P = P)
    (hD : D = D * P + P * D) :
    P * D * P = 0 ∧ (1 - P) * D * (1 - P) = 0 ∧ D = P * D * (1 - P) + (1 - P) * D * P := by
  have h1 : P * D * P = 0 := by
    have h : P * D * P = P * D * P + P * D * P :=
      calc P * D * P = P * (D * P + P * D) * P := by rw [← hD]
        _ = P * D * (P * P) + (P * P) * D * P := by noncomm_ring
        _ = P * D * P + P * D * P := by rw [hP]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have h2 : (1 - P) * D * (1 - P) = 0 :=
    calc (1 - P) * D * (1 - P) = D - (D * P + P * D) + P * D * P := by noncomm_ring
      _ = 0 := by rw [← hD, h1, sub_self, add_zero]
  refine ⟨h1, h2, ?_⟩
  have h3 : P * D * (1 - P) + (1 - P) * D * P = D * P + P * D - (P * D * P + P * D * P) := by
    noncomm_ring
  rw [h3, h1, add_zero, sub_zero]
  exact hD

/-- **First derivative of a curve of idempotents.** In a normed `ℝ`-algebra `𝔸`, if
`P t * P t = P t` for every `t` and `P` has derivative `D` at `t₀`, then
`D = D * P t₀ + P t₀ * D`. This is the product rule for `P * P` (`HasDerivAt.mul`, which keeps
the order of the factors) together with uniqueness of derivatives. -/
theorem derivative_of_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {P : ℝ → 𝔸} {D : 𝔸} {t₀ : ℝ} (hP : ∀ t, P t * P t = P t) (hD : HasDerivAt P D t₀) :
    D = D * P t₀ + P t₀ * D := by
  have h2 : HasDerivAt (P * P) (D * P t₀ + P t₀ * D) t₀ := hD.mul hD
  have hfun : P * P = P := funext hP
  rw [hfun] at h2
  exact hD.unique h2

/-- **Second derivative of a curve of idempotents.** In a normed `ℝ`-algebra `𝔸`, if
`P t * P t = P t` for every `t`, `P` has derivative `P' t` at every `t`, and `P'` has
derivative `S` at `t₀`, then `S = S * P t₀ + 2 * (P' t₀ * P' t₀) + P t₀ * S`. Proof:
differentiate the identity `P' = P' * P + P * P'` of `derivative_of_idempotent`. -/
theorem secondDerivative_of_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {P P' : ℝ → 𝔸} {S : 𝔸} {t₀ : ℝ} (hP : ∀ t, P t * P t = P t)
    (hP' : ∀ t, HasDerivAt P (P' t) t) (hS : HasDerivAt P' S t₀) :
    S = S * P t₀ + 2 * (P' t₀ * P' t₀) + P t₀ * S := by
  have h : HasDerivAt (P' * P + P * P')
      (S * P t₀ + P' t₀ * P' t₀ + (P' t₀ * P' t₀ + P t₀ * S)) t₀ :=
    HasDerivAt.add (hS.mul (hP' t₀)) ((hP' t₀).mul hS)
  have hfun : P' * P + P * P' = P' :=
    funext fun t => (derivative_of_idempotent hP (hP' t)).symm
  rw [hfun] at h
  calc S = S * P t₀ + P' t₀ * P' t₀ + (P' t₀ * P' t₀ + P t₀ * S) := hS.unique h
    _ = S * P t₀ + 2 * (P' t₀ * P' t₀) + P t₀ * S := by noncomm_ring

/-- **Twice-differentiated identity, summed over directions.** Let `S i` be second derivatives
of an idempotent `P` in directions `i`, so that `S i = S i * P + 2 * (D i * D i) + P * S i`
(`secondDerivative_of_idempotent`), and let `T` be a first-order term with `T = T * P + P * T`
(for instance a drift term `∑ᵢ fᵢ • D i` with real coefficients; not proved here). For
`L = -(∑ i, S i) + T`, the model of the nonnegative operator applied to `P`:
`L * P + P * L - L = 2 * ∑ i, D i * D i`. Idempotence of `P` is not needed for this step. -/
theorem laplacian_identity {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {P T L : R}
    {D S : ι → R} (hS : ∀ i, S i = S i * P + 2 * (D i * D i) + P * S i)
    (hT : T = T * P + P * T) (hL : L = -(∑ i, S i) + T) :
    L * P + P * L - L = 2 * ∑ i, D i * D i := by
  have hsum : ∑ i, S i = (∑ i, S i) * P + 2 * (∑ i, D i * D i) + P * ∑ i, S i :=
    calc ∑ i, S i = ∑ i, (S i * P + 2 * (D i * D i) + P * S i) :=
          Finset.sum_congr rfl fun i _ => hS i
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have e1 : (∑ i, S i) - (∑ i, S i) * P - P * ∑ i, S i = 2 * ∑ i, D i * D i := by
    nth_rewrite 1 [hsum]
    abel
  have e2 : T * P + P * T - T = 0 := by
    nth_rewrite 3 [hT]
    abel
  subst hL
  calc (-(∑ i, S i) + T) * P + P * (-(∑ i, S i) + T) - (-(∑ i, S i) + T)
      = ((∑ i, S i) - (∑ i, S i) * P - P * ∑ i, S i) + (T * P + P * T - T) := by noncomm_ring
    _ = 2 * ∑ i, D i * D i := by rw [e1, e2, add_zero]

/-- **The left side under the eigen-equation.** In an `ℝ`-algebra, if `P` is idempotent and
`L = λ • (P - (r / k) • 1)` (the page's `𝓛P = λ(P - (r/k)I)`), then
`L * P + P * L - L = λ • ((1 - 2 * r / k) • P + (r / k) • 1)`. Only `P * P = P` is used; no
condition on `k` is needed (with Lean's `r / 0 = 0` both sides still agree). -/
theorem spectral_value {R : Type*} [Ring R] [Algebra ℝ R] {P L : R} (lam r k : ℝ)
    (hP : P * P = P) (hL : L = lam • (P - (r / k) • (1 : R))) :
    L * P + P * L - L = lam • ((1 - 2 * r / k) • P + (r / k) • (1 : R)) := by
  subst hL
  have h2 : 2 * r / k = 2 * (r / k) := by ring
  rw [h2]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hP]
  module

/-- **Compression to the kernel.** If `P` is idempotent and every `D i` satisfies
`D i = D i * P + P * D i`, then `(1 - P) * (∑ i, D i * D i) * (1 - P) = ∑ i, D i * P * D i`.
For self-adjoint `D i` the right side is the page's `(dP)* P dP`. With `B = P D (1 - P)`,
which carries the kernel of `P` into its image, `D P D = B* B`: it acts on the kernel of `P`
and vanishes on the image, and it measures the squared norm of the part of the derivative
retained by the projection connection. -/
theorem compression {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {P : R} {D : ι → R}
    (hP : P * P = P) (hD : ∀ i, D i = D i * P + P * D i) :
    (1 - P) * (∑ i, D i * D i) * (1 - P) = ∑ i, D i * P * D i := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDi := hD i
  set X := D i
  have e1 : X * X = X * X * P + X * P * X :=
    calc X * X = X * (X * P + P * X) := by rw [← hDi]
      _ = X * X * P + X * P * X := by noncomm_ring
  have e2 : X * X = X * P * X + P * (X * X) :=
    calc X * X = (X * P + P * X) * X := by rw [← hDi]
      _ = X * P * X + P * (X * X) := by noncomm_ring
  have hPX : P * (X * X) = X * X * P := by
    have h := e1.symm.trans e2
    rw [add_comm (X * X * P)] at h
    exact (add_left_cancel h).symm
  calc (1 - P) * (X * X) * (1 - P) = X * X - P * (X * X) - X * X * P + P * (X * X) * P := by
        noncomm_ring
    _ = X * X - X * X * P - X * X * P + X * X * P * P := by rw [hPX]
    _ = X * X - X * X * P := by rw [mul_assoc (X * X) P P, hP]; abel
    _ = X * P * X := by rw [sub_eq_iff_eq_add, add_comm]; exact e1

/-- **Energy on the kernel.** In an `ℝ`-algebra, let `P` be idempotent, `D i` and `S i` first
and second derivatives as in `offDiagonal_of_idempotent` and `laplacian_identity`, `T` a drift
term with `T = T * P + P * T`, and suppose the eigen-equation
`-(∑ i, S i) + T = λ • (P - (r / k) • 1)`. Then
`∑ i, D i * P * D i = (λ * r / (2 * k)) • (1 - P)`, the page's
`(dP)* P dP = (λr/(2k))(I - P)`. Proof: `laplacian_identity` and `spectral_value` give
`2 ∑ DᵢDᵢ = λ((1 - 2r/k)P + (r/k)I)`; compress by `1 - P` (`compression`), which kills `P`. -/
theorem kernel_energy {R : Type*} [Ring R] [Algebra ℝ R] {ι : Type*} [Fintype ι] {P T : R}
    {D S : ι → R} (lam r k : ℝ) (hP : P * P = P) (hD : ∀ i, D i = D i * P + P * D i)
    (hS : ∀ i, S i = S i * P + 2 * (D i * D i) + P * S i) (hT : T = T * P + P * T)
    (hL : -(∑ i, S i) + T = lam • (P - (r / k) • (1 : R))) :
    (∑ i, D i * P * D i) = (lam * r / (2 * k)) • (1 - P) := by
  have hb := laplacian_identity hS hT rfl
  have hc := spectral_value lam r k hP hL
  have hcomp := compression hP hD
  have q0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have q1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have q2 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, q0, sub_zero]
  have h2 : (2 : ℝ) • (∑ i, D i * P * D i) = (lam * (r / k)) • (1 - P) :=
    calc (2 : ℝ) • (∑ i, D i * P * D i)
        = (1 - P) * (2 * ∑ i, D i * D i) * (1 - P) := by
          rw [← hcomp, two_smul, two_mul]; noncomm_ring
      _ = (1 - P) * (lam • ((1 - 2 * r / k) • P + (r / k) • (1 : R))) * (1 - P) := by
          rw [← hb, hc]
      _ = (lam * (r / k)) • (1 - P) := by
          simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, q1, smul_zero,
            zero_add, q2, smul_smul]
  have h1 : (∑ i, D i * P * D i) = ((1 : ℝ) / 2) • ((2 : ℝ) • ∑ i, D i * P * D i) := by
    rw [smul_smul]; norm_num
  rw [h1, h2, smul_smul]
  congr 1
  ring

/-- **The normalization for `k = r + 1`.** For a natural number `r ≥ 1` and `k = r + 1`:
`1 - r/k = 1/k` (so the average of `I - P` is `I/k` once the average of `P` is `(r/k)I`),
`(k/r) · (λr/(2k)) · (1/k) = λ/(2k)` (the energy quotient of the sections
`s_w = √(k/r) P w`), and `(k/r)(r/k) = 1` (these sections are isometric). The hypothesis
`r ≥ 1` is used to divide by `r`. -/
theorem normalization (r : ℕ) (hr : 1 ≤ r) (lam : ℝ) :
    1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) ∧
      ((r : ℝ) + 1) / r * (lam * r / (2 * ((r : ℝ) + 1))) * (1 / ((r : ℝ) + 1)) =
        lam / (2 * ((r : ℝ) + 1)) ∧
      ((r : ℝ) + 1) / r * (r / ((r : ℝ) + 1)) = 1 := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hk : (r : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp

/-- **The quotient of the projected sections (sufficiency, `#converse`).** Let `k = r + 1`
with `r ≥ 1`, and let `P`, `D i`, `S i`, `T` be as in `kernel_energy` with eigenvalue
`λ ≠ 0`: `-(∑ i, S i) + T = λ • (P - (r / k) • 1)`. Let `A : R →ₗ[ℝ] M` be any linear map
that kills `𝓛P = -(∑ i, S i) + T` (for the page, `A` is integration against the weighted
measure, and `∫ 𝓛P dν = 0`; this is a hypothesis here). Then
`(k / r) • A P = A 1` (the sections `s_w = √(k/r) P w` are `L²`-isometric),
`A (1 - P) = (1 / k) • A 1`, and `(k / r) • A (∑ i, D i * P * D i) = (λ / (2 * k)) • A 1`,
which is the energy quotient `λ/(2k)`. The readings as isometry and as a quotient assume `A`
is normalized, `A 1 = 1` (normalized integration). `λ ≠ 0` is used to get `A P = (r/k) • A 1` from
`A (𝓛P) = 0`; `r ≥ 1` to divide by `r`. -/
theorem converse_quotient {R : Type*} [Ring R] [Algebra ℝ R] {M : Type*} [AddCommGroup M]
    [Module ℝ M] {ι : Type*} [Fintype ι] {P T : R} {D S : ι → R} (A : R →ₗ[ℝ] M) (lam : ℝ)
    (r : ℕ) (hr : 1 ≤ r) (hlam : lam ≠ 0) (hP : P * P = P)
    (hD : ∀ i, D i = D i * P + P * D i)
    (hS : ∀ i, S i = S i * P + 2 * (D i * D i) + P * S i) (hT : T = T * P + P * T)
    (hL : -(∑ i, S i) + T = lam • (P - ((r : ℝ) / ((r : ℝ) + 1)) • (1 : R)))
    (hA : A (-(∑ i, S i) + T) = 0) :
    (((r : ℝ) + 1) / r) • A P = A 1 ∧ A (1 - P) = (1 / ((r : ℝ) + 1)) • A 1 ∧
      (((r : ℝ) + 1) / r) • A (∑ i, D i * P * D i) = (lam / (2 * ((r : ℝ) + 1))) • A 1 := by
  obtain ⟨n1, n2, n3⟩ := normalization r hr lam
  have hAP : A P = ((r : ℝ) / ((r : ℝ) + 1)) • A 1 := by
    rw [hL, map_smul, map_sub, map_smul, smul_eq_zero] at hA
    rcases hA with h | h
    · exact absurd h hlam
    · exact sub_eq_zero.mp h
  have hA1P : A (1 - P) = (1 / ((r : ℝ) + 1)) • A 1 := by
    rw [map_sub, hAP, ← n1, sub_smul, one_smul]
  refine ⟨?_, hA1P, ?_⟩
  · rw [hAP, smul_smul, n3, one_smul]
  · rw [kernel_energy lam (r : ℝ) ((r : ℝ) + 1) hP hD hS hT hL, map_smul, hA1P, smul_smul,
      smul_smul, n2]

/-- Product of two rank-one matrices: `(a bᵀ)(c dᵀ) = (b · c) a dᵀ`. -/
private lemma vecMulVec_mul_vecMulVec' {n : Type*} [Fintype n] (a b c d : n → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- **Rank-one blocks (`#real`, `#blocks`).** Over `ℝ`, let `u` be a unit vector, `v ⊥ u`
(think `v = du(e)`), `P = 1 - u uᵀ` (the projection whose kernel is the line spanned by `u`),
and `D = -(v uᵀ + u vᵀ)` (the derivative of `1 - u uᵀ` when `u' = v`). Then `P * P = P`,
`D = D * P + P * D`, `D * P * D = |v|² u uᵀ` and `D * D = v vᵀ + |v|² u uᵀ`. The hypotheses
`|u| = 1` and `u · v = 0` are used in every product. -/
theorem rankOne_blocks {n : Type*} [Fintype n] [DecidableEq n] (u v : n → ℝ)
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) {P D : Matrix n n ℝ}
    (hPdef : P = 1 - vecMulVec u u) (hDdef : D = -(vecMulVec v u + vecMulVec u v)) :
    P * P = P ∧ D = D * P + P * D ∧ D * P * D = (v ⬝ᵥ v) • vecMulVec u u ∧
      D * D = vecMulVec v v + (v ⬝ᵥ v) • vecMulVec u u := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  subst hPdef hDdef
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg, one_mul, mul_one,
      vecMulVec_mul_vecMulVec', hu, huv, hvu, one_smul, zero_smul, zero_mul] <;>
    module

/-- **The block on `u^⊥` (`#blocks`, first equation).** Over `ℝ`, with `P = 1 - u uᵀ`,
`|u| = 1`, directional derivatives `v i ⊥ u` of `u` and `D i = -(v i uᵀ + u (v i)ᵀ)`, suppose
`2 * (∑ i, D i * D i) = λ • ((1 - 2r/k) • P + (r/k) • 1)` with `k = r + 1` (the output of
`laplacian_identity` and `spectral_value`). Then `∑ i, v i (v i)ᵀ = (λ / (2k)) • P` (the
page reads off that all nonzero singular values of `du` equal `√(λ/(2k))`; not proved
here). Proof: compress both sides by `P`, which
fixes `v i v iᵀ` and kills `u uᵀ`, and use `1 - r/k = 1/k`. -/
theorem real_first_block {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]
    (u : n → ℝ) (v : ι → n → ℝ) (hu : u ⬝ᵥ u = 1) (hv : ∀ i, u ⬝ᵥ v i = 0) (lam : ℝ)
    (r : ℕ) {P : Matrix n n ℝ} {D : ι → Matrix n n ℝ} (hPdef : P = 1 - vecMulVec u u)
    (hDdef : ∀ i, D i = -(vecMulVec (v i) u + vecMulVec u (v i)))
    (hsum : 2 * (∑ i, D i * D i) =
      lam • ((1 - 2 * (r : ℝ) / ((r : ℝ) + 1)) • P + ((r : ℝ) / ((r : ℝ) + 1)) • 1)) :
    (∑ i, vecMulVec (v i) (v i)) = (lam / (2 * ((r : ℝ) + 1))) • P := by
  have hPP : P * P = P := (rankOne_blocks u 0 hu (by simp) hPdef rfl).1
  have hPC : ∀ i, P * (D i * D i) * P = vecMulVec (v i) (v i) := by
    intro i
    have hvu : v i ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hv i
    rw [(rankOne_blocks u (v i) hu (hv i) hPdef (hDdef i)).2.2.2, hPdef]
    simp only [mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, vecMulVec_mul_vecMulVec', hu, hv, hvu, one_smul, zero_smul, zero_mul]
    module
  have hk : (r : ℝ) + 1 ≠ 0 := by positivity
  have key : (2 : ℝ) • (∑ i, vecMulVec (v i) (v i)) =
      lam • ((1 - 2 * (r : ℝ) / ((r : ℝ) + 1)) • P + ((r : ℝ) / ((r : ℝ) + 1)) • P) := by
    have h := congrArg (fun X => P * X * P) hsum
    simp only [two_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hPC, smul_mul_assoc,
      mul_smul_comm, smul_add, mul_one, hPP] at h
    rw [two_smul, ← Finset.sum_add_distrib, h, two_mul, smul_add]
  have h1 : (∑ i, vecMulVec (v i) (v i)) =
      ((1 : ℝ) / 2) • ((2 : ℝ) • ∑ i, vecMulVec (v i) (v i)) := by
    rw [smul_smul]; norm_num
  rw [h1, key, ← add_smul, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

end RicciFlow.Geometry.ProjectionDerivatives
