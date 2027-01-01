/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedPoissonForm
import RicciFlow.Analysis.Elliptic.WeightedSmoothPoisson

/-! Agreement of the normalized weak Poisson form with its strong operator. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The normalized weak form is the weighted pairing with `L_f v + Pi_f v`.
The averaging term is included explicitly. -/
theorem weightedPoissonForm_expNeg_smooth_eq_integral (g : SmoothRiemannianMetric I M)
    (f u v : C^∞⟮I, M; ℝ⟯) :
    weightedPoissonForm g (expNegDensity f)
      (smoothToH1Compl g (⟨u, u.contMDiff⟩ : SmoothScalar g))
      (smoothToH1Compl g (⟨v, v.contMDiff⟩ : SmoothScalar g)) =
    ∫ x : M, (expNegDensity f x * u x) * (positiveWeightedLaplacian g f v x +
      ∫ y : M, expNegDensity f y * v y ∂riemannianVolumeMeasure I M g)
        ∂riemannianVolumeMeasure I M g := by
  have hD : weightedDirichletForm g (expNegDensity f)
      (smoothToH1Compl g (⟨u, u.contMDiff⟩ : SmoothScalar g))
      (smoothToH1Compl g (⟨v, v.contMDiff⟩ : SmoothScalar g)) =
      ∫ x : M, (expNegDensity f x * u x) * positiveWeightedLaplacian g f v x
        ∂riemannianVolumeMeasure I M g := by
    calc
      _ = ∫ x : M, g.inner x (gradFun g u x) (gradFun g v x) ∂weightedVolume g f :=
        weightedDirichletForm_expNeg_smooth g f ⟨u, u.contMDiff⟩ ⟨v, v.contMDiff⟩
      _ = ∫ x : M, u x * positiveWeightedLaplacian g f v x ∂weightedVolume g f :=
        (positiveWeightedLaplacian_green g f u v).symm
      _ = _ := by
        rw [integral_weightedVolume]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
          change (u x * positiveWeightedLaplacian g f v x) * Real.exp (-f x) =
            (Real.exp (-f x) * u x) * positiveWeightedLaplacian g f v x
          ring))
  rw [weightedPoissonForm_apply, hD, weightedMean_smooth, weightedMean_smooth]
  have hcont := (expNegDensity f).contMDiff.continuous.mul u.contMDiff.continuous
  have hL : Continuous (positiveWeightedLaplacian g f v) :=
    (weightedLaplacian_contMDiff g f v).continuous.neg
  symm
  simp_rw [mul_add]
  have h1 : Integrable (fun x : M =>
      expNegDensity f x * u x * positiveWeightedLaplacian g f v x)
      (riemannianVolumeMeasure I M g) :=
    (hcont.mul hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : M => expNegDensity f x * u x *
      (∫ y : M, expNegDensity f y * v y ∂riemannianVolumeMeasure I M g))
      (riemannianVolumeMeasure I M g) :=
    (hcont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add h1 h2, integral_mul_const]

end RicciFlow.Analysis
