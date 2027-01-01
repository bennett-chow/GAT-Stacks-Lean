/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameDerivative
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The coefficient energy identity for one-forms in a smooth frame

The curl term carries the factor `1/2` required by the normalized metric on
alternating two-forms. The scalar divergence term is the square of the negative
trace, so its sign disappears. The derivative entries are actual derivatives
along smooth tangent fields and integration uses actual Riemannian volume.

The energy identity needs no orthonormality or parallel connection: its explicit
remainder is expressed using the actual Lie brackets and divergences of the
fields. In a parallel orthonormal frame these are torsion coefficients, with no
derivative of torsion. Identifying these coefficient energies with the intrinsic
form operators is a separate geometric step.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

private theorem curl_algebra (A : ι → ι → ℝ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, (A i j - A j i) ^ 2) + (∑ i, A i i) ^ 2 =
      (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, ∑ j, (A i i * A j j - A i j * A j i) := by
  have hswap : (∑ i, ∑ j, (A j i) ^ 2) = ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_comm
  have hdiag : (∑ i, A i i) ^ 2 = ∑ i, ∑ j, A i i * A j j := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hexp : (∑ i, ∑ j, (A i j - A j i) ^ 2) =
      2 * (∑ i, ∑ j, (A i j) ^ 2) - 2 * (∑ i, ∑ j, A i j * A j i) := by
    calc
      _ = (∑ i, ∑ j, (A i j) ^ 2) + (∑ i, ∑ j, (A j i) ^ 2) -
          2 * (∑ i, ∑ j, A i j * A j i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hswap]; ring
  rw [hexp, hdiag]
  simp only [Finset.sum_sub_distrib]
  ring

variable [T2Space M] [CompactSpace M]
/-- The normalized curl--trace identity integrated against actual Riemannian volume. -/
theorem integralSmooth_curl_divergence_energy (g : SmoothRiemannianMetric I M)
    (A : ι → ι → C^∞⟮I, M; ℝ⟯) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, integralSmooth g ((A i j - A j i) ^ 2)) +
      integralSmooth g ((∑ i, A i i) ^ 2) =
      (∑ i, ∑ j, integralSmooth g ((A i j) ^ 2)) +
        ∑ i, ∑ j, integralSmooth g (A i i * A j j - A i j * A j i) := by
  have h : (1 / 2 : ℝ) • (∑ i, ∑ j, (A i j - A j i) ^ 2) +
      (∑ i, A i i) ^ 2 =
      (∑ i, ∑ j, (A i j) ^ 2) +
        ∑ i, ∑ j, (A i i * A j j - A i j * A j i) := by
    ext x
    have hs (F : ι → C^∞⟮I, M; ℝ⟯) : (∑ i, F i) x = ∑ i, F i x :=
      map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
    simpa [hs] using curl_algebra (fun i j => A i j x)
  have hi := congrArg (integralSmooth g) h
  simpa only [map_add, map_smul, map_sum, smul_eq_mul] using hi

/-- Exact derivative energy with a first-order bracket/divergence remainder. -/
theorem oneForm_energy_identity [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, integralSmooth g
        ((directionalDerivative (X i) (u j) - directionalDerivative (X j) (u i)) ^ 2)) +
      integralSmooth g ((∑ i, directionalDerivative (X i) (u i)) ^ 2) =
      (∑ i, ∑ j, integralSmooth g ((directionalDerivative (X i) (u j)) ^ 2)) +
        ∑ i, ∑ j, ∫ x,
          -u i x * mvfderiv I (u j) x (VectorField.mlieBracket I (X i) (X j) x) +
            u i x * directionalDerivative (X i) (u j) x * divergence g (X j) x -
            u i x * directionalDerivative (X j) (u j) x * divergence g (X i) x
          ∂(riemannianVolumeMeasure I M g) := by
  rw [integralSmooth_curl_divergence_energy]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (directionalDerivative (X i) (u j))]
  exact integralSmooth_cross_derivatives_eq_bracket g (X i) (X j) (u i) (u j)

end DifferentialGeometry.Geometry.Hodge.Frame
