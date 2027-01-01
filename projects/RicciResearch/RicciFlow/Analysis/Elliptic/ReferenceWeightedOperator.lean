/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ReferenceMetricLaplacian
import RicciFlow.Analysis.Elliptic.WeightedSpectralOperator
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! The normalized weighted Laplacian for an arbitrary geometric metric on
one fixed reference metric's scalar Sobolev spaces. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- `L_(g,f) + Pi_(g,f)` on the fixed reference scale of `q`. The averaging
term uses the actual volume density from `g` to `q`; no mass normalization
is needed to define this bounded operator. -/
def referenceWeightedPoissonHsOperator (q g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    TensorHs q 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 0 (k : ℝ) :=
  -scalarHsReferenceLaplacian q g k +
    (∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
      (appHs q 0 0 k (scalarCc q (atlasLaplacianPrincipal g p i j *
        ⟨tangentSectionAction (atlasDirectionalField (I := I) p i) f,
          tangentSectionAction_contMDiff _ f.contMDiff⟩))).comp
        ((scalarHsDirectionalDerivative q (atlasDirectionalField (I := I) p j) k).comp
          (tensorHsInclusion (by exact_mod_cast Nat.le_add_right (k + 1) 1)))) +
    (scalarHsMean q (riemannianVolumeDensitySmoothMap q g * expNegDensity f)
      (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).smulRight
        (smoothScalarToHs q (k : ℝ) 1)

/-- The operator realizes exactly the original weighted Laplacian and
weighted mean, including the geometric metric's volume measure. -/
theorem referenceWeightedPoissonHsOperator_smooth
    (q g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (k : ℕ) (u : C^∞⟮I, M; ℝ⟯) :
    referenceWeightedPoissonHsOperator q g f k (smoothScalarToHs q ((k + 2 : ℕ) : ℝ) u) =
      smoothScalarToHs q (k : ℝ) (positiveWeightedLaplacianLinear g f u +
        (∫ x, expNegDensity f x * u x ∂riemannianVolumeMeasure I M g) • 1) := by
  classical
  let D (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
      (v : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
    ⟨tangentSectionAction X v, tangentSectionAction_contMDiff X v.contMDiff⟩
  have hd (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
      scalarHsDirectionalDerivative q X k (smoothScalarToHs q ((k + 1 : ℕ) : ℝ) u) =
        smoothScalarToHs q (k : ℝ) (D X u) :=
    scalarHsDirectionalDerivative_smoothScalarToHs q X k u
  let lu : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g u, Δ_g_contMDiff g u⟩
  have hlu : scalarHsReferenceLaplacian q g k
      (smoothScalarToHs q ((k + 2 : ℕ) : ℝ) u) = smoothScalarToHs q (k : ℝ) lu :=
    scalarHsReferenceLaplacian_smoothScalarToHs q g k u
  have hm : (∫ x, (riemannianVolumeDensitySmoothMap q g * expNegDensity f) x * u x
      ∂riemannianVolumeMeasure I M q) =
      ∫ x, expNegDensity f x * u x ∂riemannianVolumeMeasure I M g := by
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
    apply integral_congr_ae
    filter_upwards [] with x
    change (riemannianVolumeDensity q g x * expNegDensity f x) * u x =
      riemannianVolumeDensity q g x * (expNegDensity f x * u x)
    ring
  simp only [referenceWeightedPoissonHsOperator, add_apply, neg_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    hlu, tensorHsInclusion_smoothScalarToHs,
    hd, appHs_smoothScalarToHs, scalarHsMean_smoothScalarToHs, hm,
    ← map_neg, ← map_sum, ← map_smul, ← map_add]
  apply congrArg (smoothScalarToHs q (k : ℝ))
  ext x
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
  change -lu x + (ContMDiffMap.evalRingHom x : C^∞⟮I, M; ℝ⟯ →+* ℝ)
    (∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
      atlasLaplacianPrincipal g p i j * D (atlasDirectionalField (I := I) p i) f *
        D (atlasDirectionalField (I := I) p j) u) + _ = _
  simp only [map_sum, map_mul]
  have hg := inner_gradFun_eq_atlasDirectional g f.contMDiff u.contMDiff x
  change -ΔG g u x +
    (∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
      (atlasLaplacianPrincipal g p i j x *
        tangentSectionAction (atlasDirectionalField (I := I) p i) f x) *
        tangentSectionAction (atlasDirectionalField (I := I) p j) u x) + _ = _
  rw [← hg]
  change -ΔG g u x + g.inner x (gradFun g f x) (gradFun g u x) + _ =
    -(ΔG g u x - g.inner x (gradFun g f x) (gradFun g u x)) + _
  ring

/-- With equal reference and geometric metrics this is the already
constructed normalized weighted operator, as equality of bounded maps. -/
theorem referenceWeightedPoissonHsOperator_self
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    referenceWeightedPoissonHsOperator g g f k = weightedPoissonHsOperator g f k := by
  ext u : 1
  refine (smoothScalarToHs_denseRange g (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
  intro v
  rw [referenceWeightedPoissonHsOperator_smooth, weightedPoissonHsOperator_smooth]

end RicciFlow.Analysis
