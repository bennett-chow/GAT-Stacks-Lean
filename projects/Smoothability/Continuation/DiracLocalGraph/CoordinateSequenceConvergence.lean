import Continuation.DiracLocalGraph.CoordinateLpIdentification
import Continuation.DiracLocalGraph.LpSequenceConvergence

/-! Original chart-value and first-derivative convergence from exact coordinate identities. -/
noncomputable section
namespace IndexTheory.Index.CoordinateSequenceConvergence
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open HermitianSectionChartReconstruction HermitianScalarMultiplier
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open HermitianSectionH1

open CoordinateLpIdentification
variable (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
  (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
  (hηa : tsupport η ⊆ (chartAt H a).source)
  (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
  (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
  (u : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → F)

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- Exact original smooth chart values converge from the Euclidean representative error.
Their MemLp witnesses are produced from the original coordinates, not assumed. -/
theorem tendsto_smoothChartL2_of_eLpNorm_sub
    (he : ∀ n, chartCoordinatesLinear I a b η
      (toSection I (riemannianVolumeMeasure I M g) (s n)) = u n)
    (U : Lp F 2 (volume : Measure EuStd))
    (hU : Tendsto (fun n => eLpNorm (fun y => u n y - U y) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothChartL2 I g a b hη hηa hηb (s n)) atTop (𝓝 U) := by
  have hu (n : ℕ) : MemLp (u n) 2 volume := by
    rw [← he n]
    exact chartCoordinates_memLp I a b hη hηa hηb
      (toSection I (riemannianVolumeMeasure I M g) (s n))
  have hclasses : (fun n => smoothChartL2 I g a b hη hηa hηb (s n)) =
      fun n => (hu n).toLp (u n) :=
    funext fun n => smoothChartL2_eq_toLp_of_coordinates
      I g a b hη hηa hηb (s n) (u n) (hu n) (he n)
  rw [hclasses]
  exact Smoothability.DiracLocalGraph.tendsto_toLp_of_eLpNorm_sub u hu U hU

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- The actual original directional derivative classes converge from their representative errors.
The same global coordinate identity supplies the classical derivative and its MemLp witness. -/
theorem tendsto_derivativeL2_of_eLpNorm_sub
    (he : ∀ n, chartCoordinatesLinear I a b η
      (toSection I (riemannianVolumeMeasure I M g) (s n)) = u n)
    (v : EuStd)
    (U' : Lp F 2 (volume : Measure EuStd))
    (hU' : Tendsto (fun n => eLpNorm
      (fun y => fderiv ℝ (u n) y v - U' y) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => derivativeL2Linear I a b hη hηa hηb v
      (toSection I (riemannianVolumeMeasure I M g) (s n))) atTop (𝓝 U') := by
  have hdu (n : ℕ) : MemLp (fun y => fderiv ℝ (u n) y v) 2 volume := by
    rw [← he n]
    exact chartCoordinates_fderiv_memLp I a b hη hηa hηb
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v
  have hclasses : (fun n => derivativeL2Linear I a b hη hηa hηb v
      (toSection I (riemannianVolumeMeasure I M g) (s n))) =
      fun n => (hdu n).toLp (fun y => fderiv ℝ (u n) y v) :=
    funext fun n => derivativeL2_eq_toLp_of_coordinates
      I g a b hη hηa hηb (s n) (u n) v (hdu n) (he n)
  rw [hclasses]
  exact Smoothability.DiracLocalGraph.tendsto_toLp_of_eLpNorm_sub
    (fun n y => fderiv ℝ (u n) y v) hdu U' hU'

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- Value and all actual basis-first-partial classes converge simultaneously on the same sequence.
This is only coordinate L2 convergence, with no H1 or graph identification. -/
theorem tendsto_coordinate_firstJets_of_eLpNorm_sub
    (he : ∀ n, chartCoordinatesLinear I a b η
      (toSection I (riemannianVolumeMeasure I M g) (s n)) = u n)
    (U : Lp F 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E) → Lp F 2 (volume : Measure EuStd))
    (hU : Tendsto (fun n => eLpNorm (fun y => u n y - U y) 2 volume) atTop (𝓝 0))
    (hUj : ∀ j, Tendsto (fun n => eLpNorm
      (fun y => fderiv ℝ (u n) y (EuclideanSpace.single j 1) - Uj j y)
        2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothChartL2 I g a b hη hηa hηb (s n)) atTop (𝓝 U) ∧
      ∀ j, Tendsto (fun n => derivativeL2Linear I a b hη hηa hηb
        (EuclideanSpace.single j 1)
        (toSection I (riemannianVolumeMeasure I M g) (s n))) atTop (𝓝 (Uj j)) :=
  ⟨tendsto_smoothChartL2_of_eLpNorm_sub I g a b hη hηa hηb s u he U hU,
    fun j => tendsto_derivativeL2_of_eLpNorm_sub I g a b hη hηa hηb s u he
      (EuclideanSpace.single j 1) (Uj j) (hUj j)⟩

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- The same representative limits supply exactly the coordinate Cauchy inputs of the existing
supported H1 bound. No support or H1 conclusion is asserted by this generic adapter. -/
theorem cauchy_coordinate_firstJets_of_eLpNorm_sub
    (he : ∀ n, chartCoordinatesLinear I a b η
      (toSection I (riemannianVolumeMeasure I M g) (s n)) = u n)
    (U : Lp F 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E) → Lp F 2 (volume : Measure EuStd))
    (hU : Tendsto (fun n => eLpNorm (fun y => u n y - U y) 2 volume) atTop (𝓝 0))
    (hUj : ∀ j, Tendsto (fun n => eLpNorm
      (fun y => fderiv ℝ (u n) y (EuclideanSpace.single j 1) - Uj j y)
        2 volume) atTop (𝓝 0)) :
    CauchySeq (fun n => smoothChartL2 I g a b hη hηa hηb (s n)) ∧
      ∀ j, CauchySeq (fun n => derivativeL2Linear I a b hη hηa hηb
        (EuclideanSpace.single j 1)
        (toSection I (riemannianVolumeMeasure I M g) (s n))) := by
  have h := tendsto_coordinate_firstJets_of_eLpNorm_sub
    I g a b hη hηa hηb s u he U Uj hU hUj
  exact ⟨h.1.cauchySeq, fun j => (h.2 j).cauchySeq⟩

end IndexTheory.Index.CoordinateSequenceConvergence
