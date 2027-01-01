/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameFormEnergy
import RicciFlow.Geometry.Hodge.FrameFiniteOutput

/-!
# Direct Gaffney estimate for actual forms in every positive degree

In a global smooth orthonormal frame parallel for the supplied connection,
uniform ordered torsion bound `t` gives the explicit nonsharp constant
`3 * p * n^3` in degree `p`. The leading derivative-energy coefficient is one.
The argument combines the proved geometric frame energy identity, scalar
integration by parts, and the finite-output remainder estimate. It requires no
curvature or derivative-of-torsion estimate. Common nonnegative rescaling covers
probability-volume normalization without a volume-dependent constant.

The operators in the prime energy are actual alternation and contraction of D.
Comparison with ordinary d and the Levi-Civita codifferential, and covariant H1
completion/coercivity, remain separate analytic steps.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The all-degree remainder has explicit first-order torsion bound with constant 3*p*n^3. -/
theorem abs_form_remainder_le [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    |(k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
        integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v)))| ≤
      3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t *
        Real.sqrt (l2Pairing g (k + 1) α α) * Real.sqrt (formDerivativeEnergy g X α) := by
  have h := abs_sum_integralSmooth_oneFormRemainder_le g D X hframe horth hD ht hT
    (fun (v : Fin k → ι) i => formCoefficient X α (Fin.cons i v))
  rw [sum_coefficientEnergy_formCoefficient g X hframe horth,
    sum_derivativeEnergy_formCoefficient] at h
  have hfac : 0 ≤ ((k + 1).factorial : ℝ) := Nat.cast_nonneg _
  have hi : 0 ≤ (k.factorial : ℝ)⁻¹ := by positivity
  have hf : (k.factorial : ℝ)⁻¹ * ((k + 1).factorial : ℝ) = k + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  calc
    _ = (k.factorial : ℝ)⁻¹ * |∑ v : Fin k → ι,
        integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v)))| := by
      rw [abs_mul, abs_of_nonneg hi]
    _ ≤ (k.factorial : ℝ)⁻¹ *
        (3 * (Fintype.card ι : ℝ)^3 * t *
          Real.sqrt (((k + 1).factorial : ℝ) * l2Pairing g (k + 1) α α) *
          Real.sqrt (((k + 1).factorial : ℝ) * formDerivativeEnergy g X α)) :=
      mul_le_mul_of_nonneg_left h hi
    _ = _ := by
      rw [Real.sqrt_mul hfac, Real.sqrt_mul hfac]
      calc
        _ = ((k.factorial : ℝ)⁻¹ * Real.sqrt ((k + 1).factorial : ℝ)^2) *
            (3 * (Fintype.card ι : ℝ)^3 * t *
              Real.sqrt (l2Pairing g (k + 1) α α) * Real.sqrt (formDerivativeEnergy g X α)) := by
          ring
        _ = _ := by rw [Real.sq_sqrt hfac, hf]; ring

/-- Direct prime Gaffney inequality for actual forms in every positive degree. -/
theorem sqrt_formDerivativeEnergy_le [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    Real.sqrt (formDerivativeEnergy g X α) ≤ Real.sqrt (primeFormEnergy g D X α) +
      3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (l2Pairing g (k + 1) α α) := by
  let a := 3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t *
    Real.sqrt (l2Pairing g (k + 1) α α)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let R := (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
    integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v)))
  have h : |R| ≤ a * Real.sqrt (formDerivativeEnergy g X α) :=
    abs_form_remainder_le g D X hframe horth hD ht hT α
  have he : primeFormEnergy g D X α = formDerivativeEnergy g X α + R :=
    primeFormEnergy_eq_derivative_add_remainder g D X hframe horth hD α
  have hn := neg_le_abs R
  have hsqD := Real.sq_sqrt (formDerivativeEnergy_nonneg g X α)
  have hsqP := Real.sq_sqrt (primeFormEnergy_nonneg g D X α)
  have hD0 := Real.sqrt_nonneg (formDerivativeEnergy g X α)
  have hP0 := Real.sqrt_nonneg (primeFormEnergy g D X α)
  change Real.sqrt (formDerivativeEnergy g X α) ≤ Real.sqrt (primeFormEnergy g D X α) + a
  by_contra hneg
  have hpos : 0 < (Real.sqrt (formDerivativeEnergy g X α) -
      Real.sqrt (primeFormEnergy g D X α) - a) *
      (Real.sqrt (formDerivativeEnergy g X α) + Real.sqrt (primeFormEnergy g D X α)) := by
    apply mul_pos
    · linarith
    · linarith
  nlinarith

/-- Common nonnegative rescaling preserves the dimension-and-degree-only constant. -/
theorem sqrt_formDerivativeEnergy_le_scaled [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * formDerivativeEnergy g X α) ≤ Real.sqrt (c * primeFormEnergy g D X α) +
      3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t *
        Real.sqrt (c * l2Pairing g (k + 1) α α) := by
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hc]
  have h := mul_le_mul_of_nonneg_left
    (sqrt_formDerivativeEnergy_le g D X hframe horth hD ht hT α) (Real.sqrt_nonneg c)
  nlinarith

end DifferentialGeometry.Geometry.Hodge.Frame
