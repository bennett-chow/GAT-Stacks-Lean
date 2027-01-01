/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCovariantPairing
import RicciFlow.Geometry.Hodge.FrameNormalizedCoefficients
/-!
# Genuine common weights for the coupled two-form/scalar system

The scalar weight is the real power of epsilon plus the sum of the actual
normalized two-form and scalar squared norms. Its construction uses the proved
normalized mixed-degree coefficient array. Joint principal positivity and the
full nonlinear-test and scalar-power derivative estimates keep the components
together. No separate weighted positivity is asserted for either component.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

private def pairDegree (a : σ × Bool) : ℕ := if a.2 then 2 else 0
private def pairFamily (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0) :
    (a : σ × Bool) → DifferentialForm I M (pairDegree a)
  | (a, false) => s a
  | (a, true) => R a

/-- A common smooth power of epsilon plus the actual squared two-form/scalar norm. -/
def regularizedCoupledFormPower
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  regularizedCoefficientPower (normalizedFormCoefficients X pairDegree (pairFamily R s)) ε hε q

omit [T2Space M] in
/-- The weight uses the original metric and exactly the exterior-power normalization. -/
theorem regularizedCoupledFormPower_apply (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    regularizedCoupledFormPower X R s ε hε q x =
      (ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 0).inner x (s a x) (s a x))) ^ q := by
  change (regularizedCoefficientNormSq _ ε x) ^ q = _
  rw [regularizedCoefficientNormSq_apply,
    sum_normalizedFormCoefficients_sq g X hframe horth]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Joint principal positivity for the actual two-form/scalar common weight. -/
theorem coupled_weighted_covariant_pairing_ge (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (x : M) :
    let w := regularizedCoupledFormPower X R s ε hε q
    w x * ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
      covariantFormPairingDensity g D X (s a) (s a) x) ≤
    ∑ a, (covariantFormPairingDensity g D X (R a) (scalarMultiply w (R a)) x +
      covariantFormPairingDensity g D X (s a) (scalarMultiply w (s a)) x) := by
  intro w
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_family_covariant_pairing_ge g D X hframe horth hD
      pairDegree (pairFamily R s) ε hε hq i x)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  dsimp only [pairDegree, pairFamily] at h
  simp only [covariantFormPairingDensity, ← Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum] at h
  convert h using 1 <;> rfl

/-- The true common nonlinear test has its full covariant derivative bounded jointly. -/
theorem coupled_weighted_covariant_sq_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    let w := regularizedCoupledFormPower X R s ε hε q
    ∑ a, (covariantFormPairingDensity g D X (scalarMultiply w (R a))
        (scalarMultiply w (R a)) x +
      covariantFormPairingDensity g D X (scalarMultiply w (s a)) (scalarMultiply w (s a)) x) ≤
    2 * (1 + 4 * q ^ 2) * (w x) ^ 2 *
      ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
        covariantFormPairingDensity g D X (s a) (s a) x) := by
  intro w
  let u := normalizedFormCoefficients X pairDegree (pairFamily R s)
  have hr : 0 ≤ regularizedCoefficientNormSq u ε x := by
    rw [regularizedCoefficientNormSq_apply]
    positivity
  have hp : (regularizedCoefficientNormSq u ε x) ^ (2 * q) = (w x) ^ 2 := by
    change _ = (regularizedCoefficientNormSq u ε x ^ q) ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    congr 1
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_family_covariant_sq_le g D X hframe horth hD
      pairDegree (pairFamily R s) ε hε q i x)
  simp only [← Finset.mul_sum] at h
  change _ ≤ 2 * (1 + 4 * q ^ 2) * (regularizedCoefficientNormSq u ε x) ^ (2 * q) * _ at h
  rw [hp] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  dsimp only [pairDegree, pairFamily] at h
  simp only [covariantFormPairingDensity, ← Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  convert h using 1 <;> rfl

/-- The scalar Sobolev test has the original coupled derivative energy. -/
theorem coupled_power_derivative_sq_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    ∑ i, (directionalDerivative (X i)
      (regularizedCoupledFormPower X R s ε hε ((q + 1) / 2)) x) ^ 2 ≤
    (q + 1) ^ 2 * regularizedCoupledFormPower X R s ε hε q x *
      ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
        covariantFormPairingDensity g D X (s a) (s a) x) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    regularized_family_power_derivative_sq_le g D X hframe horth hD
      pairDegree (pairFamily R s) ε hε q i x)
  simp only [← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool] at h
  dsimp only [pairDegree, pairFamily] at h
  simp only [covariantFormPairingDensity, ← Finset.sum_add_distrib]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  convert h using 1 <;> rfl

end DifferentialGeometry.Geometry.Hodge.Frame
