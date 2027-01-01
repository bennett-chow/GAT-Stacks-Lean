import IndexTheory.Index.ActualCoulombCoefficientRegularity4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCenterNormalization4
open DifferentialGeometry.Geometry.Connection
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4 ScalarFrameVector4
  ActualCoulombDirectionalFormula4 Spin4.ChartCoefficients4 Spin4.CutoffPrincipal4
  FirstOrderGraphMollification
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- The existing Euclidean chart coordinate of its own center. -/
def centerCoordinate (p : M) : EuStd := toEuclidean (extChartAt I p p)

/-- The exact linear equivalence from the physical orthonormal covector model
to the chart's frozen metric-frame directions at its own center. -/
def centerDirectionEquiv (p : M) : R4 ≃L[ℝ] EuStd :=
  (((q (C.indexAt p) p).toContinuousLinearEquiv g).symm.trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) p)).trans toEuclidean

omit hm hq Q [I.Boundaryless] [BoundarylessManifold I M] in
/-- Center directions are the actual pushed frame values, not a supplied basis. -/
theorem pushedFrame_center (p : M) (r : Fin 4) :
    pushedFrameDirection (C := C) g q p p r (centerCoordinate (I := I) p) =
      centerDirectionEquiv C g q p (coordinateDirection r) := by
  unfold pushedFrameDirection centerCoordinate
  rw [ContinuousLinearEquiv.symm_apply_apply,frameChartDirection_center]
  rfl

omit hm hq Q [I.Boundaryless] [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem chartInverse_center (p : M) :
    chartInverse (I := I) p (centerCoordinate (I := I) p) = p := by
  unfold chartInverse centerCoordinate
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I p).left_inv (mem_extChartAt_source p)

omit g q hm hq Q [I.Boundaryless] [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem centerCoordinate_mem_domain (p : M) :
    centerCoordinate (I := I) p ∈ chartCoefficientDomain (C := C) p p := by
  apply (mem_chartCoefficientDomain (C := C) p p _).mpr
  constructor
  · simpa only [centerCoordinate,ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target p
  · rw [chartInverse_center]
    exact C.mem_baseSet_at p

/-- The actual variable metric frame measured against its frozen center basis. -/
def normalizedFrameDirection (p : M) (r : Fin 4) (y : EuStd) : R4 :=
  (centerDirectionEquiv C g q p).symm (pushedFrameDirection (C := C) g q p p r y)

omit hm hq Q [I.Boundaryless] [BoundarylessManifold I M] in
theorem normalizedFrame_center (p : M) (r : Fin 4) :
    normalizedFrameDirection C g q p r (centerCoordinate (I := I) p) = coordinateDirection r := by
  unfold normalizedFrameDirection
  rw [pushedFrame_center,ContinuousLinearEquiv.symm_apply_apply]

/-- Principal coefficients in the actual frozen center-direction family. -/
def normalizedPrincipal (p : M) (k : Fin 4) (y : EuStd) : R4 →L[ℝ] (ℝ × C6) :=
  ChartCoefficientAlgebra.principalCoefficient
    (fun r => normalizedFrameDirection C g q p r y)
    (fun r => coulombSymbol (coordinateDirection r)) k

omit hm hq Q [I.Boundaryless] [BoundarylessManifold I M] in
theorem normalizedPrincipal_center (p : M) (k : Fin 4) :
    normalizedPrincipal C g q p k (centerCoordinate (I := I) p) = coulombSymbol (coordinateDirection k) := by
  unfold normalizedPrincipal ChartCoefficientAlgebra.principalCoefficient
  simp only [normalizedFrame_center]
  simp [coordinateDirection]

include hq in
omit hm Q [BoundarylessManifold I M] in
theorem normalizedPrincipal_continuousOn (p : M) (k : Fin 4) :
    ContinuousOn (normalizedPrincipal C g q p k) (chartCoefficientDomain (C := C) p p) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  unfold normalizedPrincipal ChartCoefficientAlgebra.principalCoefficient
  apply ContDiffAt.sum
  intro r _
  exact (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp _
    (centerDirectionEquiv C g q p).symm.contDiff.contDiffAt).comp y
      (frameDirection_contDiffAt C g q hq p p r hy)).smul contDiffAt_const

end IndexTheory.Index.CoulombCenterNormalization4
#print axioms IndexTheory.Index.CoulombCenterNormalization4.normalizedPrincipal_center
#lint- only unusedArguments simpNF synTaut
