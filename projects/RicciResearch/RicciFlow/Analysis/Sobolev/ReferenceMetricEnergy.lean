/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarEnergy
import RicciFlow.Analysis.Sobolev.ReferenceMetricLaplacian
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! Geometric scalar H1 energy as a bounded form on a different reference
Sobolev space, using fixed global directional derivatives and the volume ratio. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace BigOperators

namespace RicciFlow.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def firstDerivative (q : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    TensorHs q 0 0 1 →L[ℝ] TensorHs q 0 0 0 :=
  (TensorHs.castEquiv (by norm_num : ((0 : ℕ) : ℝ) = 0)
    ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((scalarHsDirectionalDerivative q X 0).comp
        (TensorHs.castEquiv (by norm_num : (1 : ℝ) = ((0+1 : ℕ) : ℝ))
          ).toContinuousLinearEquiv.toContinuousLinearMap)

private def action (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (w : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨tangentSectionAction X w, tangentSectionAction_contMDiff X w.contMDiff⟩

private theorem firstDerivative_smooth (q : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (w : C^∞⟮I, M; ℝ⟯) :
    firstDerivative q X (smoothScalarToHs q 1 w) = smoothScalarToHs q 0 (action X w) := by
  have hd : scalarHsDirectionalDerivative q X 0
      (smoothScalarToHs q ((0+1 : ℕ) : ℝ) w) =
      smoothScalarToHs q ((0 : ℕ) : ℝ) (action X w) :=
    scalarHsDirectionalDerivative_smoothScalarToHs q X 0 w
  change TensorHs.castEquiv (by norm_num : ((0 : ℕ) : ℝ) = 0)
    (scalarHsDirectionalDerivative q X 0
      (TensorHs.castEquiv (by norm_num : (1 : ℝ) = ((0+1 : ℕ) : ℝ))
        (smoothScalarToHs q 1 w))) = _
  rw [castEquiv_smoothScalarToHs, hd, castEquiv_smoothScalarToHs]

/-- The mass-plus-Dirichlet form of `g`, as a bounded bilinear form on
`H1(q)`, with the actual volume ratio and inverse metric coefficients. -/
def scalarReferenceH1Form (q g : SmoothRiemannianMetric I M) :
    TensorHs q 0 0 1 →L[ℝ] TensorHs q 0 0 1 →L[ℝ] ℝ :=
  (scalarH0WeightedForm q (riemannianVolumeDensitySmoothMap q g)).bilinearComp
    (tensorHsInclusion (by norm_num : (0 : ℝ) ≤ 1))
    (tensorHsInclusion (by norm_num : (0 : ℝ) ≤ 1)) +
  ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
    (scalarH0WeightedForm q
      (riemannianVolumeDensitySmoothMap q g * atlasLaplacianPrincipal g p i j)).bilinearComp
      (firstDerivative q (atlasDirectionalField (I := I) p i))
      (firstDerivative q (atlasDirectionalField (I := I) p j))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem integral_mass (q g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) :
    (∫ x, riemannianVolumeDensitySmoothMap q g x * u x * v x
      ∂riemannianVolumeMeasure I M q) = ∫ x, u x * v x ∂riemannianVolumeMeasure I M g := by
  conv_rhs => rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
  apply integral_congr_ae
  filter_upwards with x
  change riemannianVolumeDensity q g x * u x * v x =
    riemannianVolumeDensity q g x * (u x * v x)
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem integral_atlas_sum (q : SmoothRiemannianMetric I M)
    (f : M → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → M → ℝ)
    (hf : ∀ p i j, Integrable (f p i j) (riemannianVolumeMeasure I M q)) :
    (∫ x, ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j, f p i j x
      ∂riemannianVolumeMeasure I M q) =
      ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
        ∫ x, f p i j x ∂riemannianVolumeMeasure I M q := by
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hf p i j)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf p i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf p i j)

omit [NeZero (Module.finrank ℝ E)] in
private theorem integral_gradient (q g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) :
    (∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
      ∫ x, (riemannianVolumeDensitySmoothMap q g * atlasLaplacianPrincipal g p i j) x *
        action (atlasDirectionalField (I := I) p i) u x *
        action (atlasDirectionalField (I := I) p j) v x
        ∂riemannianVolumeMeasure I M q) =
      ∫ x, g.inner x (gradFun g u x) (gradFun g v x)
        ∂riemannianVolumeMeasure I M g := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let D (p : M) (i : Fin (Module.finrank ℝ E)) (w : C^∞⟮I, M; ℝ⟯) :=
    action (atlasDirectionalField (I := I) p i) w
  let f (p : M) (i j : Fin (Module.finrank ℝ E)) (x : M) : ℝ :=
    riemannianVolumeDensity q g x * atlasLaplacianPrincipal g p i j x * D p i u x * D p j v x
  have hf (p : M) (i j : Fin (Module.finrank ℝ E)) :
      Integrable (f p i j) (riemannianVolumeMeasure I M q) :=
    ((((riemannianVolumeDensitySmoothMap q g).contMDiff.mul
      (atlasLaplacianPrincipal g p i j).contMDiff).mul (D p i u).contMDiff).mul
        (D p j v).contMDiff).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  change (∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
    ∫ x, f p i j x ∂riemannianVolumeMeasure I M q) = _
  rw [← integral_atlas_sum q f hf]
  conv_rhs => rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_gradFun_eq_atlasDirectional g u.contMDiff v.contMDiff]
  simp only [smul_eq_mul, Finset.mul_sum, f, D, action, mul_assoc]
  rfl

/-- On smooth functions the reference-space form is precisely the H1 inner
product of the geometric metric, so it compares the same scalar functions. -/
theorem scalarReferenceH1Form_smooth (q g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) :
    scalarReferenceH1Form q g (smoothScalarToHs q 1 u) (smoothScalarToHs q 1 v) =
      ⟪smoothScalarToHs g 1 u, smoothScalarToHs g 1 v⟫_ℝ := by
  classical
  simp only [scalarReferenceH1Form, add_apply, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, tensorHsInclusion_smoothScalarToHs,
    firstDerivative_smooth, scalarH0WeightedForm_smooth]
  rw [integral_mass, integral_gradient, inner_smoothScalarToHs_one]

end RicciFlow.Analysis
