/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameGaffney

/-!
# Finite-output direct coefficient Gaffney estimate

Summing the actual scalar frame energy identities and applying finite
Cauchy--Schwarz gives the same Gaffney constant for any finite output space.
The constant depends on the tangent-frame cardinality only, not on the output
cardinality. Either index type may be empty. These are actual componentwise
Riemannian integrals; all-degree ordinary form complexes and H1 identification
remain separate consumers.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Finite-output integral remainder estimate with an output-independent constant. -/
theorem abs_sum_integralSmooth_oneFormRemainder_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (u : σ → ι → C^∞⟮I, M; ℝ⟯) :
    |∑ a, integralSmooth g (oneFormRemainder g X (u a))| ≤
      3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (∑ a, coefficientEnergy g (u a)) *
        Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) := by
  let C := 3 * (Fintype.card ι : ℝ)^3 * t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ a, |integralSmooth g (oneFormRemainder g X (u a))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, C * (Real.sqrt (coefficientEnergy g (u a)) *
        Real.sqrt (oneFormDerivativeEnergy g X (u a))) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [C, mul_assoc] using
        abs_integralSmooth_oneFormRemainder_le g D X hframe horth hD ht
          (fun x i j k => (abs_torsionCoefficient_le_orderedTorsionNorm g D X x i j k).trans
            (hT x)) (u a)
    _ = C * ∑ a, Real.sqrt (coefficientEnergy g (u a)) *
        Real.sqrt (oneFormDerivativeEnergy g X (u a)) := (Finset.mul_sum ..).symm
    _ ≤ C * (Real.sqrt (∑ a, coefficientEnergy g (u a)) *
        Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a))) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
        (fun a => coefficientEnergy_nonneg g (u a))
        (fun a => oneFormDerivativeEnergy_nonneg g X (u a))) hC
    _ = _ := by ring

/-- Direct one-form coefficient Gaffney estimate for any finite number of outputs. -/
theorem sqrt_sum_oneFormDerivativeEnergy_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (u : σ → ι → C^∞⟮I, M; ℝ⟯) :
    Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) ≤
      Real.sqrt (∑ a, oneFormPrimeEnergy g X (u a)) +
        3 * (Fintype.card ι : ℝ)^3 * t * Real.sqrt (∑ a, coefficientEnergy g (u a)) := by
  let a := 3 * (Fintype.card ι : ℝ)^3 * t *
    Real.sqrt (∑ a, coefficientEnergy g (u a))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h := abs_sum_integralSmooth_oneFormRemainder_le g D X hframe horth hD ht hT u
  have he : (∑ a, oneFormPrimeEnergy g X (u a)) =
      (∑ a, oneFormDerivativeEnergy g X (u a)) +
        ∑ a, integralSmooth g (oneFormRemainder g X (u a)) := by
    simp only [oneFormPrimeEnergy_eq_derivative_add_remainder, Finset.sum_add_distrib]
  have hn := neg_le_abs (∑ a, integralSmooth g (oneFormRemainder g X (u a)))
  have hsqD := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun a _ =>
    oneFormDerivativeEnergy_nonneg g X (u a))
  have hsqP := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun a _ =>
    oneFormPrimeEnergy_nonneg g X (u a))
  have hD0 := Real.sqrt_nonneg (∑ a, oneFormDerivativeEnergy g X (u a))
  have hP0 := Real.sqrt_nonneg (∑ a, oneFormPrimeEnergy g X (u a))
  change |∑ a, integralSmooth g (oneFormRemainder g X (u a))| ≤
    a * Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) at h
  change Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) ≤
    Real.sqrt (∑ a, oneFormPrimeEnergy g X (u a)) + a
  by_contra hneg
  have hpos : 0 <
      (Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) -
        Real.sqrt (∑ a, oneFormPrimeEnergy g X (u a)) - a) *
      (Real.sqrt (∑ a, oneFormDerivativeEnergy g X (u a)) +
        Real.sqrt (∑ a, oneFormPrimeEnergy g X (u a))) := by
    apply mul_pos <;> linarith
  nlinarith [mul_nonneg ha hP0]
end DifferentialGeometry.Geometry.Hodge.Frame
