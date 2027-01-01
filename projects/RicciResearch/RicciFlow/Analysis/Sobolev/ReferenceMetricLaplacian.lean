/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralDirectionalDerivative
import RicciFlow.Geometry.Operator.AtlasDirectionalLaplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! The scalar Laplacian of one metric as a bounded operator on the Sobolev
spaces of another, fixed reference metric. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The actual geometric Laplacian of `g`, realized from `H^(k+2)(q)` to
`H^k(q)` for an arbitrary fixed reference metric `q`. -/
def scalarHsReferenceLaplacian (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    TensorHs q 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 0 (k : ℝ) :=
  ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
    ((appHs q 0 0 k (scalarCc q (atlasLaplacianPrincipal g p i j))).comp
      ((scalarHsDirectionalDerivative q (atlasDirectionalField (I := I) p i) k).comp
        (scalarHsDirectionalDerivative q (atlasDirectionalField (I := I) p j) (k + 1))) -
      ∑ l, (appHs q 0 0 k (scalarCc q (atlasLaplacianCorrection g p i j l))).comp
        ((scalarHsDirectionalDerivative q (atlasDirectionalField (I := I) p l) k).comp
          (tensorHsInclusion (by exact_mod_cast Nat.le_add_right (k + 1) 1))))

private def direction
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (u : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨tangentSectionAction X u, tangentSectionAction_contMDiff X u.contMDiff⟩

/-- The reference-space realization agrees with the actual geometric
Laplacian on the dense subspace of smooth functions. -/
theorem scalarHsReferenceLaplacian_smoothScalarToHs
    (q g : SmoothRiemannianMetric I M) (k : ℕ) (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsReferenceLaplacian q g k (smoothScalarToHs q ((k + 2 : ℕ) : ℝ) u) =
      smoothScalarToHs q (k : ℝ) ⟨ΔG g u, Δ_g_contMDiff g u⟩ := by
  classical
  have hd (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
      (m : ℕ) (v : C^∞⟮I, M; ℝ⟯) :
      scalarHsDirectionalDerivative q X m (smoothScalarToHs q ((m + 1 : ℕ) : ℝ) v) =
        smoothScalarToHs q (m : ℝ) (direction X v) :=
    scalarHsDirectionalDerivative_smoothScalarToHs q X m v
  simp only [scalarHsReferenceLaplacian, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_smoothScalarToHs, hd, appHs_smoothScalarToHs, ← map_sub, ← map_sum]
  apply congrArg (smoothScalarToHs q (k : ℝ))
  ext x
  have h := laplacian_eq_atlasDirectional g u.contMDiff x
  rw [laplacian_levi_eq g u.contMDiff x] at h
  change (ContMDiffMap.evalRingHom x) _ = ΔG g u x
  simp only [map_sum, map_sub, map_mul]
  exact h.symm

/-- When the reference and geometric metrics coincide, the realization is
the existing spectral Laplacian, with only the Sobolev-index notation changed. -/
theorem scalarHsReferenceLaplacian_self (q : SmoothRiemannianMetric I M) (k : ℕ) :
    scalarHsReferenceLaplacian q q k =
      (tensorScaleLaplacian (g := q) (r := 0) (s := 0) (k : ℝ)).comp
        (TensorHs.castEquiv
          (by push_cast; ring : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2)
          ).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext u : 1
  refine (smoothScalarToHs_denseRange q (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
  intro v
  rw [scalarHsReferenceLaplacian_smoothScalarToHs, ContinuousLinearMap.comp_apply]
  change _ = tensorScaleLaplacian (k : ℝ) (TensorHs.castEquiv _ (smoothScalarToHs q _ v))
  rw [castEquiv_smoothScalarToHs, tensorScaleLaplacian_smoothScalarToHs]

end RicciFlow.Analysis
