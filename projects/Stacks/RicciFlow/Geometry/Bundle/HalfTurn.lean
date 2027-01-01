/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A half-turn and the sharp constant

Source: Differential Geometry Stacks Project, Foundations, The connection Laplacian,
"A half-turn and the sharp constant" (`connection-laplacian/projective.html#half-turn`,
also `#real`).

Parameterize a circle of length `π` by `0 ≤ θ ≤ π`. In the plane take the orthonormal pair
`x = (cos θ, sin θ)` and `u = (-sin θ, cos θ)`. The fiber at `θ` is the line spanned by `u`,
with projection `P = u uᵀ`; the connection differentiates in the plane and projects back.
Since `u(θ + π) = -u(θ)`, this is a Möbius line.

* `projection_energy`: `u′ = -x`, `P′ = u′ uᵀ + u u′ᵀ`, `tr (P′ᵀ P′) = 2`, so `L = √2 P` has
  `|L′|² = 4`.
* `sections_orthonormal`: `s₁ = -√2 sin θ u` and `s₂ = √2 cos θ u` are orthonormal for the
  normalized measure `π⁻¹ dθ`, periodic of period `π`, and `s₁ s₁ᵀ + s₂ s₂ᵀ = 2 P`.
* `projected_derivative`: `P sᵢ′ = D sᵢ` (the coefficient's derivative times `u`),
  `|D s₁|² + |D s₂|² = 2`, so `|L′|² = 2 (|D s₁|² + |D s₂|²)`: the factor two in the matrix
  energy inequality is attained pointwise. The coefficients have `-f″ = f`; `sin 2θ` and
  `cos 2θ` have `-f″ = 4 f`.
* `sphere_projected_derivative`, `sphere_projected_energy`: on the unit sphere of `ℝᵏ`,
  with `P(x) = I - x xᵀ` and `s = c P w`, the projected derivative along a velocity `Y` is
  `-c ⟪x, w⟫ Y`, and over `r` orthonormal velocities the squared norms sum to
  `c² r ⟪x, w⟫² = k ⟪x, w⟫²` when `c² = k / r`. For `k = 2`, `r = 1` this is the circle.

The integration over projective space, the symmetry identity `∫ x xᵀ = I / k`, and the
spectral conclusions `λ₁ = 2k`, `μᵢ = 1` are left to the text.
-/

open Real Matrix

namespace RicciFlow.Geometry.HalfTurn

/-- The unit position vector `x(θ) = (cos θ, sin θ)` in the plane. -/
noncomputable def pos (θ : ℝ) : Fin 2 → ℝ := ![cos θ, sin θ]

/-- The unit frame `u(θ) = (-sin θ, cos θ)` of the line perpendicular to `x(θ)`. -/
noncomputable def frame (θ : ℝ) : Fin 2 → ℝ := ![-sin θ, cos θ]

/-- The orthogonal projection `P(θ) = u uᵀ` onto the fiber line. -/
noncomputable def proj (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (frame θ) (frame θ)

/-- The derivative `P' = u' uᵀ + u u'ᵀ` of the projection, with `u' = -x`. -/
noncomputable def projDeriv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  vecMulVec (-pos θ) (frame θ) + vecMulVec (frame θ) (-pos θ)

/-- The coefficient `-√2 sin θ` of the first section. -/
noncomputable def coef₁ (θ : ℝ) : ℝ := -(√2 * sin θ)

/-- The coefficient `√2 cos θ` of the second section. -/
noncomputable def coef₂ (θ : ℝ) : ℝ := √2 * cos θ

/-- The first section `s₁ = -√2 sin θ u`. -/
noncomputable def sec₁ (θ : ℝ) : Fin 2 → ℝ := coef₁ θ • frame θ

/-- The second section `s₂ = √2 cos θ u`. -/
noncomputable def sec₂ (θ : ℝ) : Fin 2 → ℝ := coef₂ θ • frame θ

/-- The covariant derivative of `s₁`: differentiate the coefficient only. -/
noncomputable def covDeriv₁ (θ : ℝ) : Fin 2 → ℝ := deriv coef₁ θ • frame θ

/-- The covariant derivative of `s₂`: differentiate the coefficient only. -/
noncomputable def covDeriv₂ (θ : ℝ) : Fin 2 → ℝ := deriv coef₂ θ • frame θ

/-- The projection `P(p) w = w - ⟪p, w⟫ p` onto the orthogonal complement of a unit vector. -/
noncomputable def sphereProj {k : ℕ} (p w : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  w - inner ℝ p w • p

/-- The frame turns with unit speed: `u′ = -x`. -/
theorem hasDerivAt_frame (θ : ℝ) : HasDerivAt frame (-pos θ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert (hasDerivAt_sin θ).neg using 1
    · funext t
      simp [frame]
    · simp [pos]
  · simpa [frame, pos] using hasDerivAt_cos θ

/-- The coefficient of `s₁` has derivative `-√2 cos θ`. -/
theorem hasDerivAt_coef₁ (θ : ℝ) : HasDerivAt coef₁ (-(√2 * cos θ)) θ :=
  ((hasDerivAt_sin θ).const_mul (√2)).neg

/-- The coefficient of `s₂` has derivative `-√2 sin θ`. -/
theorem hasDerivAt_coef₂ (θ : ℝ) : HasDerivAt coef₂ (-(√2 * sin θ)) θ := by
  have h := (hasDerivAt_cos θ).const_mul (√2)
  rw [mul_neg] at h
  exact h

/-- `deriv coef₁ = -√2 cos`. -/
theorem deriv_coef₁ : deriv coef₁ = fun θ => -(√2 * cos θ) :=
  funext fun θ => (hasDerivAt_coef₁ θ).deriv

/-- `deriv coef₂ = -√2 sin`. -/
theorem deriv_coef₂ : deriv coef₂ = fun θ => -(√2 * sin θ) :=
  funext fun θ => (hasDerivAt_coef₂ θ).deriv

/-- The Hilbert–Schmidt square `tr (P′ᵀ P′)` of the derivative of the projection is two.
Since `P′ = -(x uᵀ + u xᵀ)` with `x ⟂ u` unit vectors, `P′ᵀ P′ = x xᵀ + u uᵀ = I`. -/
theorem trace_projDeriv (θ : ℝ) : Matrix.trace ((projDeriv θ)ᵀ * projDeriv θ) = 2 := by
  have h := sin_sq_add_cos_sq θ
  simp [Matrix.trace, Fin.sum_univ_two, mul_apply, projDeriv, pos, frame]
  linear_combination 2 * (sin θ ^ 2 + cos θ ^ 2 + 1) * h

/-- **The projection turns at a fixed rate** (part (a)).
The frame satisfies `u′ = -x`; the projection `P = u uᵀ` has entrywise derivative
`P′ = u′ uᵀ + u u′ᵀ`; `tr (P′ᵀ P′) = 2`; and the matrix length `L = √2 P` has
`|L′|² = tr (L′ᵀ L′) = 4`. Only `sin² θ + cos² θ = 1` is used. -/
theorem projection_energy (θ : ℝ) :
    HasDerivAt frame (-pos θ) θ ∧
    (∀ i j : Fin 2, HasDerivAt (fun t => proj t i j) (projDeriv θ i j) θ) ∧
    Matrix.trace ((projDeriv θ)ᵀ * projDeriv θ) = 2 ∧
    Matrix.trace ((√2 • projDeriv θ)ᵀ * (√2 • projDeriv θ)) = 4 := by
  refine ⟨hasDerivAt_frame θ, fun i j => ?_, trace_projDeriv θ, ?_⟩
  · have hi := (hasDerivAt_pi.1 (hasDerivAt_frame θ)) i
    have hj := (hasDerivAt_pi.1 (hasDerivAt_frame θ)) j
    have e : projDeriv θ i j = (-pos θ) i * frame θ j + frame θ i * (-pos θ) j := by
      rw [projDeriv, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
    rw [e]
    exact hi.mul hj
  · rw [transpose_smul, smul_mul_smul_comm, trace_smul, trace_projDeriv]
    norm_num

/-- Pointwise `|s₁|² = 2 sin² θ`, using `|u| = 1`. -/
theorem dot_sec₁ (θ : ℝ) : dotProduct (sec₁ θ) (sec₁ θ) = 2 * sin θ ^ 2 := by
  have h := sin_sq_add_cos_sq θ
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  simp [dotProduct, Fin.sum_univ_two, sec₁, coef₁, frame]
  linear_combination sin θ ^ 2 * (sin θ ^ 2 + cos θ ^ 2) * h2 + 2 * sin θ ^ 2 * h

/-- Pointwise `|s₂|² = 2 cos² θ`, using `|u| = 1`. -/
theorem dot_sec₂ (θ : ℝ) : dotProduct (sec₂ θ) (sec₂ θ) = 2 * cos θ ^ 2 := by
  have h := sin_sq_add_cos_sq θ
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  simp [dotProduct, Fin.sum_univ_two, sec₂, coef₂, frame]
  linear_combination cos θ ^ 2 * (sin θ ^ 2 + cos θ ^ 2) * h2 + 2 * cos θ ^ 2 * h

/-- Pointwise `⟨s₁, s₂⟩ = -2 sin θ cos θ`, using `|u| = 1`. -/
theorem dot_sec₁₂ (θ : ℝ) : dotProduct (sec₁ θ) (sec₂ θ) = -(2 * (sin θ * cos θ)) := by
  have h := sin_sq_add_cos_sq θ
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  simp [dotProduct, Fin.sum_univ_two, sec₁, sec₂, coef₁, coef₂, frame]
  linear_combination -(sin θ * cos θ * (sin θ ^ 2 + cos θ ^ 2)) * h2 - 2 * sin θ * cos θ * h

/-- **Two orthonormal global sections** (part (b)).
With the normalized measure `π⁻¹ dθ` on `[0, π]`, the sections `s₁ = -√2 sin θ u` and
`s₂ = √2 cos θ u` satisfy `∫|s₁|² = ∫|s₂|² = 1` and `∫⟨s₁, s₂⟩ = 0`
(`∫₀^π sin² = ∫₀^π cos² = π/2` and `∫₀^π sin cos = 0`). Pointwise,
`s₁ s₁ᵀ + s₂ s₂ᵀ = 2 P`, so `A*A = 2P` and `L = √2 P`. The frame is twisted,
`u(θ + π) = -u(θ)`, while both sections are `π`-periodic: the coefficients change sign
with `u`. -/
theorem sections_orthonormal :
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₁ θ) (sec₁ θ)) = 1 ∧
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₂ θ) (sec₂ θ)) = 1 ∧
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, dotProduct (sec₁ θ) (sec₂ θ)) = 0 ∧
    ∀ θ : ℝ,
      vecMulVec (sec₁ θ) (sec₁ θ) + vecMulVec (sec₂ θ) (sec₂ θ) = (2 : ℝ) • proj θ ∧
      frame (θ + π) = -frame θ ∧ sec₁ (θ + π) = sec₁ θ ∧ sec₂ (θ + π) = sec₂ θ := by
  have hπ : π ≠ 0 := pi_ne_zero
  refine ⟨?_, ?_, ?_, fun θ => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [dot_sec₁, intervalIntegral.integral_const_mul, integral_sin_sq]
    field_simp
    simp
  · simp only [dot_sec₂, intervalIntegral.integral_const_mul, integral_cos_sq]
    field_simp
    simp
  · simp only [dot_sec₁₂, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_sin_mul_cos₁]
    simp
  · have h := sin_sq_add_cos_sq θ
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    rw [sec₁, sec₂, smul_vecMulVec, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul, smul_smul,
      smul_smul, ← add_smul, proj]
    congr 1
    simp only [coef₁, coef₂]
    linear_combination (sin θ ^ 2 + cos θ ^ 2) * h2 + 2 * h
  · ext i
    fin_cases i <;> simp [frame, sin_add_pi, cos_add_pi]
  · ext i
    fin_cases i <;> simp [sec₁, coef₁, frame, sin_add_pi, cos_add_pi]
  · ext i
    fin_cases i <;> simp [sec₂, coef₂, frame, sin_add_pi, cos_add_pi]


/-- Plane derivative of `s₁`: `s₁′ = coef₁ · u′ + coef₁′ · u`. -/
theorem hasDerivAt_sec₁ (θ : ℝ) :
    HasDerivAt sec₁ (coef₁ θ • -pos θ + (-(√2 * cos θ)) • frame θ) θ :=
  (hasDerivAt_coef₁ θ).smul (hasDerivAt_frame θ)

/-- Plane derivative of `s₂`: `s₂′ = coef₂ · u′ + coef₂′ · u`. -/
theorem hasDerivAt_sec₂ (θ : ℝ) :
    HasDerivAt sec₂ (coef₂ θ • -pos θ + (-(√2 * sin θ)) • frame θ) θ :=
  (hasDerivAt_coef₂ θ).smul (hasDerivAt_frame θ)

/-- `D s₁ = -√2 cos θ u`. -/
theorem covDeriv₁_eq (θ : ℝ) : covDeriv₁ θ = (-(√2 * cos θ)) • frame θ := by
  simp only [covDeriv₁, deriv_coef₁]

/-- `D s₂ = -√2 sin θ u`. -/
theorem covDeriv₂_eq (θ : ℝ) : covDeriv₂ θ = (-(√2 * sin θ)) • frame θ := by
  simp only [covDeriv₂, deriv_coef₂]

/-- **The factor two is attained pointwise** (part (c)).
Projecting the plane derivative onto the line, `P sᵢ′ = D sᵢ`, where `D sᵢ` differentiates
only the coefficient (the term with `u′ = -x` is killed by `P`, since `x ⟂ u`).
Then `|D s₁|² + |D s₂|² = 2` while `|L′|² = 4 = 2 (|D s₁|² + |D s₂|²)`. Each coefficient
satisfies `-f″ = f` (eigenvalue one for `D*D`), and `sin 2θ`, `cos 2θ` satisfy `-f″ = 4 f`
(the first positive scalar eigenvalue on a circle of length `π`). -/
theorem projected_derivative (θ : ℝ) :
    proj θ *ᵥ deriv sec₁ θ = covDeriv₁ θ ∧
    proj θ *ᵥ deriv sec₂ θ = covDeriv₂ θ ∧
    covDeriv₁ θ = (-(√2 * cos θ)) • frame θ ∧
    covDeriv₂ θ = (-(√2 * sin θ)) • frame θ ∧
    dotProduct (covDeriv₁ θ) (covDeriv₁ θ) + dotProduct (covDeriv₂ θ) (covDeriv₂ θ) = 2 ∧
    Matrix.trace ((√2 • projDeriv θ)ᵀ * (√2 • projDeriv θ)) =
      2 * (dotProduct (covDeriv₁ θ) (covDeriv₁ θ) + dotProduct (covDeriv₂ θ) (covDeriv₂ θ)) ∧
    -deriv (deriv coef₁) θ = coef₁ θ ∧
    -deriv (deriv coef₂) θ = coef₂ θ ∧
    -deriv (deriv fun t => sin (2 * t)) θ = 4 * sin (2 * θ) ∧
    -deriv (deriv fun t => cos (2 * t)) θ = 4 * cos (2 * θ) := by
  have h := sin_sq_add_cos_sq θ
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsum : dotProduct (covDeriv₁ θ) (covDeriv₁ θ) + dotProduct (covDeriv₂ θ) (covDeriv₂ θ)
      = 2 := by
    rw [covDeriv₁_eq, covDeriv₂_eq]
    simp [dotProduct, Fin.sum_univ_two, frame]
    linear_combination (sin θ ^ 2 + cos θ ^ 2) ^ 2 * h2 + 2 * (sin θ ^ 2 + cos θ ^ 2 + 1) * h
  refine ⟨?_, ?_, covDeriv₁_eq θ, covDeriv₂_eq θ, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_sec₁ θ).deriv, proj, vecMulVec_mulVec, op_smul_eq_smul, covDeriv₁_eq]
    congr 1
    simp [dotProduct, Fin.sum_univ_two, frame, pos, coef₁]
    linear_combination -(√2 * cos θ) * h
  · rw [(hasDerivAt_sec₂ θ).deriv, proj, vecMulVec_mulVec, op_smul_eq_smul, covDeriv₂_eq]
    congr 1
    simp [dotProduct, Fin.sum_univ_two, frame, pos, coef₂]
    linear_combination -(√2 * sin θ) * h
  · rw [(projection_energy θ).2.2.2, hsum]
    norm_num
  · rw [deriv_coef₁, show (fun θ => -(√2 * cos θ)) = -(fun y => √2 * cos y) from rfl,
      (((hasDerivAt_cos θ).const_mul (√2)).neg).deriv, coef₁]
    ring
  · rw [deriv_coef₂, show (fun θ => -(√2 * sin θ)) = -(fun y => √2 * sin y) from rfl,
      (((hasDerivAt_sin θ).const_mul (√2)).neg).deriv, coef₂]
    ring
  · have hd : deriv (fun t => sin (2 * t)) = fun t => cos (2 * t) * 2 := by
      funext t
      simpa using (((hasDerivAt_id t).const_mul 2).sin).deriv
    rw [hd, show (fun t => cos (2 * t) * 2) = fun y => cos (2 * id y) * 2 from rfl,
      ((((hasDerivAt_id θ).const_mul 2).cos).mul_const 2).deriv]
    simp only [id]
    ring
  · have hd : deriv (fun t => cos (2 * t)) = fun t => -sin (2 * t) * 2 := by
      funext t
      simpa using (((hasDerivAt_id t).const_mul 2).cos).deriv
    rw [hd, show (fun t => -sin (2 * t) * 2) = fun y => (-fun x => sin (2 * id x)) y * 2
      from rfl, ((((hasDerivAt_id θ).const_mul 2).sin).neg.mul_const 2).deriv]
    simp only [id]
    ring

/-- A curve on the unit sphere has velocity orthogonal to position: differentiating
`⟪x t, x t⟫ = 1` at `0` gives `2 ⟪x 0, Y⟫ = 0`. -/
theorem inner_tangent_eq_zero {k : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin k))
    (Y : EuclideanSpace ℝ (Fin k)) (hx : HasDerivAt x Y 0) (hunit : ∀ t, ‖x t‖ = 1) :
    inner ℝ (x 0) Y = 0 := by
  have h1 := hx.inner ℝ hx
  have hconst : (fun t => inner ℝ (x t) (x t)) = fun _ => (1 : ℝ) := by
    funext t
    rw [real_inner_self_eq_norm_sq, hunit]
    norm_num
  rw [hconst] at h1
  have h0 := h1.unique (hasDerivAt_const 0 1)
  rw [real_inner_comm Y] at h0 ⊢
  linarith

/-- **The projected derivative of a projected constant** (part (d), one direction).
For a curve `x` on the unit sphere of `ℝᵏ` with velocity `Y` at `0`, and
`s t = c P(x t) w` with `P(x) w = w - ⟪x, w⟫ x`, the projected derivative is
`P(x 0) s′(0) = -c ⟪x 0, w⟫ Y`. The unit-norm hypothesis gives `⟪x 0, Y⟫ = 0`, so `P` fixes
`Y` and kills the `x 0` component. -/
theorem sphere_projected_derivative {k : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin k))
    (Y : EuclideanSpace ℝ (Fin k)) (hx : HasDerivAt x Y 0) (hunit : ∀ t, ‖x t‖ = 1)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (x 0) Y = 0 ∧
    sphereProj (x 0) (deriv (fun t => c • sphereProj (x t) w) 0) =
      (-(c * inner ℝ (x 0) w)) • Y := by
  have hperp := inner_tangent_eq_zero x Y hx hunit
  refine ⟨hperp, ?_⟩
  have hin := hx.inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hsm := hin.smul hx
  have hs := ((hasDerivAt_const (0 : ℝ) w).sub hsm).const_smul c
  have hd : deriv (fun t => c • sphereProj (x t) w) 0 =
      c • (0 - (inner ℝ (x 0) w • Y + (inner ℝ (x 0) 0 + inner ℝ Y w) • x 0)) :=
    hs.deriv
  have hxx : inner ℝ (x 0) (x 0) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hunit]
    norm_num
  rw [hd, sphereProj]
  simp only [inner_smul_right, inner_sub_right, inner_add_right, inner_zero_right, hperp,
    hxx]
  module

/-- **Equality in every real rank** (part (d), summed).
Summing the projected derivatives over `r` orthonormal velocities at a point `p` of the
unit sphere of `ℝᵏ` gives `∑ |D_{Yᵢ} s|² = c² r ⟪p, w⟫²`, which equals `k ⟪p, w⟫²` when
`c² r = k` (the normalization `c = √(k/r)`). -/
theorem sphere_projected_energy {k r : ℕ} (c : ℝ) (hc : c ^ 2 * (r : ℝ) = (k : ℝ))
    (p w : EuclideanSpace ℝ (Fin k)) (x : Fin r → ℝ → EuclideanSpace ℝ (Fin k))
    (Y : Fin r → EuclideanSpace ℝ (Fin k)) (hx : ∀ i, HasDerivAt (x i) (Y i) 0)
    (hunit : ∀ i t, ‖x i t‖ = 1) (hp : ∀ i, x i 0 = p) (hY : Orthonormal ℝ Y) :
    ∑ i, ‖sphereProj p (deriv (fun t => c • sphereProj (x i t) w) 0)‖ ^ 2 =
      (k : ℝ) * inner ℝ p w ^ 2 := by
  calc ∑ i, ‖sphereProj p (deriv (fun t => c • sphereProj (x i t) w) 0)‖ ^ 2
      = ∑ _i : Fin r, (c * inner ℝ p w) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hp i, (sphere_projected_derivative (x i) (Y i) (hx i) (hunit i) c w).2,
          norm_smul, hY.1 i, Real.norm_eq_abs, mul_one, sq_abs, neg_sq]
    _ = (k : ℝ) * inner ℝ p w ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hc]
        ring

end RicciFlow.Geometry.HalfTurn
