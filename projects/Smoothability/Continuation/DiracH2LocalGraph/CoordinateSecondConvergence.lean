import Continuation.DiracLocalGraph.CoordinateSequenceConvergence
import Continuation.DiracSecondCoordinate.Donor.SecondCoordinate

/-! Original ordered second-coordinate convergence from exact coordinate identities. -/
noncomputable section
namespace IndexTheory.Index.CoordinateSecondConvergence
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

open HermitianSectionH2

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- An exact global coordinate identity identifies the original ordered second-partial class. -/
theorem secondDerivativeL2_eq_toLp_of_coordinates
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (ψ : EuStd → F) (v w : EuStd)
    (hψ : MemLp (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z v) y w) 2 volume)
    (he : chartCoordinatesLinear I a b η (toSection I _ s) = ψ) :
    secondDerivativeL2Linear I a b hη hηa hηb v w (toSection I _ s) =
      hψ.toLp (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z v) y w) := by
  apply Lp.ext
  filter_upwards [(secondDerivativeCoordinates_memLp I a b hη hηa hηb
    (toSection I _ s) v w).coeFn_toLp, hψ.coeFn_toLp] with y hy hz
  exact hy.trans ((congrArg (fun f =>
    fderiv ℝ (fun z => fderiv ℝ f z v) y w) he).trans hz.symm)

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)]
  [UnitaryAtlas F V] in
/-- Original ordered second-coordinate classes converge from Euclidean representative errors.
The exact global coordinate identity produces the MemLp witnesses. -/
theorem tendsto_secondDerivativeL2_of_eLpNorm_sub
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (u : ℕ → EuStd → F)
    (he : ∀ n, chartCoordinatesLinear I a b η
      (toSection I (riemannianVolumeMeasure I M g) (s n)) = u n)
    (v w : EuStd) (U : Lp F 2 (volume : Measure EuStd))
    (hU : Tendsto (fun n => eLpNorm
      (fun y => fderiv ℝ (fun z => fderiv ℝ (u n) z v) y w - U y)
        2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => secondDerivativeL2Linear I a b hη hηa hηb v w
      (toSection I (riemannianVolumeMeasure I M g) (s n))) atTop (𝓝 U) := by
  have hu (n : ℕ) : MemLp
      (fun y => fderiv ℝ (fun z => fderiv ℝ (u n) z v) y w) 2 volume := by
    rw [← he n]
    exact secondDerivativeCoordinates_memLp I a b hη hηa hηb
      (toSection I (riemannianVolumeMeasure I M g) (s n)) v w
  have hclasses : (fun n => secondDerivativeL2Linear I a b hη hηa hηb v w
      (toSection I (riemannianVolumeMeasure I M g) (s n))) =
      fun n => (hu n).toLp (fun y => fderiv ℝ (fun z => fderiv ℝ (u n) z v) y w) :=
    funext fun n => secondDerivativeL2_eq_toLp_of_coordinates
      I g a b hη hηa hηb (s n) (u n) v w (hu n) (he n)
  rw [hclasses]
  exact Smoothability.DiracLocalGraph.tendsto_toLp_of_eLpNorm_sub
    (fun n y => fderiv ℝ (fun z => fderiv ℝ (u n) z v) y w) hu U hU

end IndexTheory.Index.CoordinateSecondConvergence
