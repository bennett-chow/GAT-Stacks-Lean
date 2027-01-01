/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarL2
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-! Scalar spectral Sobolev inner products as geometric volume integrals,
and bounded weighted L2 pairings on the same scalar scale. -/

noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace BigOperators
namespace RicciFlow.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At order zero, the spectral inner product is the actual volume L2 pairing. -/
theorem inner_smoothScalarToHs_zero (g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) :
    ⟪smoothScalarToHs g 0 u, smoothScalarToHs g 0 v⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolumeMeasure I M g := by
  have h := scalarHsToLp_inner_smooth g (le_refl (0 : ℝ)) u v
  change ⟪scalarH0EquivLp g (tensorHsInclusion (le_refl (0 : ℝ)) (smoothScalarToHs g 0 u)),
    scalarH0EquivLp g (tensorHsInclusion (le_refl (0 : ℝ)) (smoothScalarToHs g 0 v))⟫_ℝ = _ at h
  rw [tensorHsInclusion_refl_apply, tensorHsInclusion_refl_apply,
    (scalarH0EquivLp g).inner_map_map] at h
  exact h

/-- The scalar spectral H1 inner product is mass plus Dirichlet energy
for the same Riemannian metric. -/
theorem inner_smoothScalarToHs_one (g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) :
    ⟪smoothScalarToHs g 1 u, smoothScalarToHs g 1 v⟫_ℝ =
      (∫ x, u x * v x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g u x) (gradFun g v x)
          ∂riemannianVolumeMeasure I M g := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let lv : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g v, Δ_g_contMDiff g v⟩
  have hc : ⟪smoothScalarToHs g 1 u, smoothScalarToHs g 1 v⟫_ℝ =
      ⟪smoothScalarToHs g 0 u, smoothScalarToHs g 0 (v-lv)⟫_ℝ := by
    rw [TensorHs.inner_def, TensorHs.inner_def]
    apply tsum_congr
    intro i
    have hv := congrArg (fun w => TensorHs.coeff w i)
      (tensorOneSubLaplacianEquiv_smoothScalarToHs g 0 v)
    rw [tensorOneSubLaplacianEquiv_coeff] at hv
    change (1 + TensorEigenIdx.lambda i) * (smoothScalarToHs g (0+2) v).coeff i =
      (smoothScalarToHs g 0 (v-lv)).coeff i at hv
    rw [← hv]
    simp only [smoothScalarToHs_apply, ccTensorToHs_coeff, tensorSobolevWeight,
      Real.rpow_zero, Real.rpow_one]
    ring
  rw [hc, inner_smoothScalarToHs_zero]
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    u.contMDiff v.contMDiff (HasCompactSupport.of_compactSpace _)
  change (∫ x, g.inner x (gradFun g u x) (gradFun g v x)
    ∂riemannianVolumeMeasure I M g) =
      -(∫ x, u x * ΔG g v x ∂riemannianVolumeMeasure I M g) at hgreen
  rw [hgreen, ← sub_eq_add_neg]
  change (∫ x, u x * (v x - ΔG g v x) ∂riemannianVolumeMeasure I M g) = _
  simp_rw [mul_sub]
  exact integral_sub
    ((u.contMDiff.continuous.mul v.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((u.contMDiff.continuous.mul (Δ_g_contMDiff g v).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
private theorem h0_mul_smooth (g : SmoothRiemannianMetric I M)
    (a u : C^∞⟮I, M; ℝ⟯) :
    scalarH0ContinuousMul g (a : C(M, ℝ)) (smoothScalarToHs g 0 u) =
      smoothScalarToHs g 0 (a*u) := by
  rw [smoothScalarToHs_apply, scalarH0ContinuousMul_ccTensorToHs, smoothScalarToHs_apply]
  congr 1
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext_scalar0
  funext x
  rw [scalar0_smul_cc, scalar0_scalarCc, scalar0_scalarCc]
  rfl

/-- Integration of a product against a smooth weight as a bounded bilinear
form on the scalar H0 space. -/
def scalarH0WeightedForm (g : SmoothRiemannianMetric I M) (a : C^∞⟮I, M; ℝ⟯) :
    TensorHs g 0 0 0 →L[ℝ] TensorHs g 0 0 0 →L[ℝ] ℝ :=
  (innerSL ℝ : TensorHs g 0 0 0 →L[ℝ] TensorHs g 0 0 0 →L[ℝ] ℝ).bilinearComp
    (scalarH0ContinuousMul g (a : C(M, ℝ))) (ContinuousLinearMap.id ℝ _)

/-- The bounded form agrees with the prescribed weighted volume integral
on the dense smooth subspace. -/
theorem scalarH0WeightedForm_smooth (g : SmoothRiemannianMetric I M)
    (a u v : C^∞⟮I, M; ℝ⟯) :
    scalarH0WeightedForm g a (smoothScalarToHs g 0 u) (smoothScalarToHs g 0 v) =
      ∫ x, a x * u x * v x ∂riemannianVolumeMeasure I M g := by
  change ⟪scalarH0ContinuousMul g (a : C(M, ℝ)) (smoothScalarToHs g 0 u),
    smoothScalarToHs g 0 v⟫_ℝ = _
  rw [h0_mul_smooth, inner_smoothScalarToHs_zero]
  rfl

end RicciFlow.Analysis
