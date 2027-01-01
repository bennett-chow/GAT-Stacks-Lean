import IndexTheory.Index.ActualCoulombChartFormula4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombCoefficientRegularity4
open DifferentialGeometry.Geometry.Connection
open ActualCoulombChartFormula4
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

include hq in
omit hm Q [BoundarylessManifold I M] in
/-- Smoothness of actual pushed metric directions follows directly from the
original coframe regularity; no connection or elliptic estimate is supplied. -/
theorem frameDirection_contDiffAt (a b : M) (r : Fin 4) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ContDiffAt ℝ ∞ (pushedFrameDirection (C := C) g q a b r) y := by
  obtain ⟨hz,hb⟩ := (mem_chartCoefficientDomain (C := C) a b y).mp hy
  have hs : chartInverse (I := I) a y ∈ (chartAt H a).source := by
    simpa only [chartInverse,extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : chartInverse (I := I) a y ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hs
  have hframe := (hq (C.indexAt b) (EuclideanSpace.single r 1)).contMDiffAt
    ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hb)
  have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hframe
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hc' : ContDiffAt ℝ ∞
      (frameChartDirection a (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)))
      (toEuclidean.symm y) :=
    (hc.comp (toEuclidean.symm y) hi).contDiffAt
  exact toEuclidean.contDiff.contDiffAt.comp y
    (hc'.comp y toEuclidean.symm.contDiff.contDiffAt)

include hq in
omit hm Q [BoundarylessManifold I M] in
/-- The explicit actual Coulomb principal coefficients are smooth on the
precise intersection of the base and spin-frame charts. -/
theorem principalCoefficient_contDiffOn (a b : M) (k : Fin (Module.finrank ℝ R4)) :
    ContDiffOn ℝ ∞ (principalCoefficient C g q a b k)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold principalCoefficient ChartCoefficientAlgebra.principalCoefficient
  apply ContDiffAt.sum
  intro r _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp y
    (frameDirection_contDiffAt C g q hq a b r hy)).smul contDiffAt_const

/-- The explicit lower-order frame coefficients are smooth in the same chart. -/
theorem zerothCoefficient_contDiffOn [T2Space M] (a b : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) :
    ContDiffOn ℝ ∞ (zerothCoefficient C g q hm hq Q a b θ)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold zerothCoefficient
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.smulRight (contDiffAt_chartInverse_comp (C := C) a b
    (fixedValue_contMDiffOn C g q hm hq Q (C.indexAt b) (θ j)) hy)

end IndexTheory.Index.ActualCoulombCoefficientRegularity4
#print axioms IndexTheory.Index.ActualCoulombCoefficientRegularity4.zerothCoefficient_contDiffOn
#lint- only unusedArguments simpNF synTaut
