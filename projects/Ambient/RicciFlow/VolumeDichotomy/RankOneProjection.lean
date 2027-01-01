/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Derivatives of a simple spectral projection

Source: `VolumeDichotomy02.tex`, Proposition `prop:jets` and the final paragraph
of Appendix B. In a fixed orthonormal eigenframe, differentiating idempotence
and commutation controls the derivative of the simple-eigenline projector by
the derivative of the operator divided by the spectral gap.

All norms here are Frobenius norms. These statements apply equally to sectional
and doubled curvature matrices, with the gap in the same normalization. They do
not identify the horizontal three-plane with its two-forms or construct smooth
spectral selection; those geometric/regularity steps remain separate.
-/

noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal projection onto a coordinate eigenline in an orthonormal frame. -/
def coordinateLineProjection (k : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => if i = k then 1 else 0)

/-- The coordinate projector is genuinely idempotent. -/
theorem coordinateLineProjection_idempotent (k : ι) :
    coordinateLineProjection k * coordinateLineProjection k = coordinateLineProjection k := by
  rw [coordinateLineProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> norm_num

omit [Fintype ι] in
/-- The coordinate projector is symmetric, hence is an orthogonal projector. -/
theorem coordinateLineProjection_transpose (k : ι) :
    (coordinateLineProjection k)ᵀ = coordinateLineProjection k :=
  Matrix.diagonal_transpose _

/-- The differentiated idempotence and commutation identities yield an entrywise
spectral-gap estimate. No derivative of an eigenvalue or eigenvector occurs. -/
theorem simpleProjection_tangent_entry_bound
    (eig : ι → ℝ) (k : ι) (dA dP : Matrix ι ι ℝ) {δ : ℝ}
    (hgap : ∀ j, j ≠ k → δ ≤ |eig k - eig j|)
    (hid : dP * coordinateLineProjection k + coordinateLineProjection k * dP = dP)
    (hcomm : dA * coordinateLineProjection k + Matrix.diagonal eig * dP =
      dP * Matrix.diagonal eig + coordinateLineProjection k * dA) (i j : ι) :
    δ * |dP i j| ≤ |dA i j| := by
  have hi := congrArg (fun B : Matrix ι ι ℝ => B i j) hid
  have hc := congrArg (fun B : Matrix ι ι ℝ => B i j) hcomm
  simp only [coordinateLineProjection, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at hi hc
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j
      simp only [ite_true, mul_one, one_mul] at hi
      have hz : dP k k = 0 := by linarith
      rw [hz, abs_zero, mul_zero]
      exact abs_nonneg _
    · simp only [hjk, ite_false, ite_true, mul_zero, zero_add, one_mul] at hc
      have heq : (eig k - eig j) * dP k j = dA k j := by nlinarith
      have heqabs := congrArg abs heq
      rw [abs_mul] at heqabs
      exact (mul_le_mul_of_nonneg_right (hgap j hjk) (abs_nonneg _)).trans_eq heqabs
  · by_cases hjk : j = k
    · subst j
      simp only [hik, ite_false, ite_true, mul_one, zero_mul, add_zero] at hc
      have heq : (eig k - eig i) * dP i k = dA i k := by nlinarith
      have heqabs := congrArg abs heq
      rw [abs_mul] at heqabs
      exact (mul_le_mul_of_nonneg_right (hgap i hik) (abs_nonneg _)).trans_eq heqabs
    · simp only [hik, hjk, ite_false, mul_zero, zero_mul, zero_add] at hi
      rw [← hi, abs_zero, mul_zero]
      exact abs_nonneg _

/-- The sharp Frobenius estimate for the tangent of a simple spectral projector.
The gap and differentiated identities are in the same fixed eigenframe. -/
theorem simpleProjection_tangent_norm_bound
    (eig : ι → ℝ) (k : ι) (dA dP : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ j, j ≠ k → δ ≤ |eig k - eig j|)
    (hid : dP * coordinateLineProjection k + coordinateLineProjection k * dP = dP)
    (hcomm : dA * coordinateLineProjection k + Matrix.diagonal eig * dP =
      dP * Matrix.diagonal eig + coordinateLineProjection k * dA) :
    δ * ‖dP‖ ≤ ‖dA‖ := by
  have hentry (i j : ι) : ‖(δ • dP) i j‖ ≤ ‖dA i j‖ := by
    change |δ * dP i j| ≤ |dA i j|
    rw [abs_mul, abs_of_nonneg hδ]
    exact simpleProjection_tangent_entry_bound eig k dA dP hgap hid hcomm i j
  have hn : ‖δ • dP‖ ≤ ‖dA‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact Real.rpow_le_rpow (norm_nonneg _) (hentry i j) (by norm_num)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ] using hn


/-- Differentiating actual projector identities produces the spectral-gap
estimate. The frame is fixed when taking derivatives; it diagonalizes the
operator and selects its isolated eigenline only at the base point. -/
theorem simpleProjection_hasDerivAt_norm_bound
    (A P : ℝ → Matrix ι ι ℝ) {t : ℝ} {dA dP : Matrix ι ι ℝ}
    (hA : HasDerivAt A dA t) (hP : HasDerivAt P dP t)
    (hid : ∀ᶠ s in 𝓝 t, P s * P s = P s)
    (hcomm : ∀ᶠ s in 𝓝 t, A s * P s = P s * A s)
    (eig : ι → ℝ) (k : ι) (hAt : A t = Matrix.diagonal eig)
    (hPt : P t = coordinateLineProjection k) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, j ≠ k → δ ≤ |eig k - eig j|) :
    ‖dP‖ ≤ ‖dA‖ / δ := by
  have hPP : (fun s => P s * P s) =ᶠ[𝓝 t] P := hid
  have hAP : (fun s => A s * P s) =ᶠ[𝓝 t] (fun s => P s * A s) := hcomm
  have hidder : dP * P t + P t * dP = dP :=
    ((hP.mul hP).congr_of_eventuallyEq hPP.symm).unique hP
  have hcommder : dA * P t + A t * dP = dP * A t + P t * dA :=
    (hA.mul hP).unique ((hP.mul hA).congr_of_eventuallyEq hAP)
  rw [hPt] at hidder
  rw [hAt, hPt] at hcommder
  exact (le_div_iff₀ hδ).2 (by
    simpa only [mul_comm] using
      simpleProjection_tangent_norm_bound eig k dA dP hδ.le hgap hidder hcommder)

section Linear
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace

/-- The gap estimate controls the whole first derivative, not only one chosen
directional derivative. The domain may be a chart model or a tangent space. -/
theorem simpleProjection_linear_tangent_norm_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eig : ι → ℝ) (k : ι) (dA dP : V →L[ℝ] Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ j, j ≠ k → δ ≤ |eig k - eig j|)
    (hid : ∀ v, dP v * coordinateLineProjection k + coordinateLineProjection k * dP v = dP v)
    (hcomm : ∀ v, dA v * coordinateLineProjection k + Matrix.diagonal eig * dP v =
      dP v * Matrix.diagonal eig + coordinateLineProjection k * dA v) :
    ‖dP‖ ≤ ‖dA‖ / δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hδ.le)
  intro v
  have hv := simpleProjection_tangent_norm_bound eig k (dA v) (dP v)
    hδ.le hgap (hid v) (hcomm v)
  have hAv := dA.le_opNorm v
  apply (mul_le_mul_iff_right₀ hδ).mp
  calc
    δ * ‖dP v‖ ≤ ‖dA v‖ := hv
    _ ≤ ‖dA‖ * ‖v‖ := hAv
    _ = δ * (‖dA‖ / δ * ‖v‖) := by field_simp [hδ.ne']

/-- The full Fréchet derivative estimate follows by restricting to straight
lines. This consumes actual differentiability of the projector and operator;
the structural identities, rather than any derivative bound, are the inputs. -/
theorem simpleProjection_hasFDerivAt_norm_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A P : V → Matrix ι ι ℝ) {x : V} {dA dP : V →L[ℝ] Matrix ι ι ℝ}
    (hA : HasFDerivAt A dA x) (hP : HasFDerivAt P dP x)
    (hid : ∀ᶠ y in 𝓝 x, P y * P y = P y)
    (hcomm : ∀ᶠ y in 𝓝 x, A y * P y = P y * A y)
    (eig : ι → ℝ) (k : ι) (hAx : A x = Matrix.diagonal eig)
    (hPx : P x = coordinateLineProjection k) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, j ≠ k → δ ≤ |eig k - eig j|) :
    ‖dP‖ ≤ ‖dA‖ / δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hδ.le)
  intro v
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const v) using 1
    · rfl
    · simp only [one_smul, zero_add]
  have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto
  have hAd := hA.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hPd := hP.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hv := simpleProjection_hasDerivAt_norm_bound
    (A ∘ fun s : ℝ => x + s • v) (P ∘ fun s : ℝ => x + s • v) hAd hPd
    (hcont.eventually hid) (hcont.eventually hcomm) eig k
    (by simpa using hAx) (by simpa using hPx) hδ hgap
  calc
    ‖dP v‖ ≤ ‖dA v‖ / δ := hv
    _ ≤ (‖dA‖ * ‖v‖) / δ := div_le_div_of_nonneg_right (dA.le_opNorm v) hδ.le
    _ = (‖dA‖ / δ) * ‖v‖ := by ring

/-- The entire first derivative tends to zero when the operator first derivative
does and the gap stays uniformly positive. -/
theorem tendsto_simpleProjection_linear_tangent_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eig : ℕ → ι → ℝ) (k : ι) (dA dP : ℕ → V →L[ℝ] Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ n j, j ≠ k → δ ≤ |eig n k - eig n j|)
    (hid : ∀ n v, dP n v * coordinateLineProjection k +
      coordinateLineProjection k * dP n v = dP n v)
    (hcomm : ∀ n v, dA n v * coordinateLineProjection k +
      Matrix.diagonal (eig n) * dP n v =
      dP n v * Matrix.diagonal (eig n) + coordinateLineProjection k * dA n v)
    (hA : Tendsto dA atTop (𝓝 0)) : Tendsto dP atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hb (n : ℕ) : ‖dP n‖ ≤ ‖dA n‖ / δ :=
    simpleProjection_linear_tangent_norm_bound (eig n) k (dA n) (dP n) hδ
      (hgap n) (hid n) (hcomm n)
  have hlim : Tendsto (fun n => ‖dA n‖ / δ) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_div] using hA.norm.div_const δ
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

end Linear

/-- Uniform spectral gap transfers vanishing operator jets to vanishing
projector jets. Only the projector's structural differentiated identities enter. -/
theorem tendsto_simpleProjection_tangent_zero
    (eig : ℕ → ι → ℝ) (k : ι) (dA dP : ℕ → Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ n j, j ≠ k → δ ≤ |eig n k - eig n j|)
    (hid : ∀ n, dP n * coordinateLineProjection k + coordinateLineProjection k * dP n = dP n)
    (hcomm : ∀ n, dA n * coordinateLineProjection k + Matrix.diagonal (eig n) * dP n =
      dP n * Matrix.diagonal (eig n) + coordinateLineProjection k * dA n)
    (hA : Tendsto dA atTop (𝓝 0)) : Tendsto dP atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hb (n : ℕ) : ‖dP n‖ ≤ ‖dA n‖ / δ := (le_div_iff₀ hδ).2 (by
    simpa only [mul_comm] using
      simpleProjection_tangent_norm_bound (eig n) k (dA n) (dP n) hδ.le
        (hgap n) (hid n) (hcomm n))
  have hlim : Tendsto (fun n => ‖dA n‖ / δ) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_div] using hA.norm.div_const δ
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

end RicciFlow.VolumeDichotomy
