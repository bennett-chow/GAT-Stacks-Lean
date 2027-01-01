import Continuation.SpinCCompatibility.Donor.HermitianSectionH1

/-! Norm formulas for the original chart-value and derivative L2 producers. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The derivative producer has exactly the L2 seminorm of its actual coordinates. -/
theorem norm_derivativeL2Linear (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet) (v : EuStd)
    (σ : ContMDiffSection I F ∞ V) :
    ‖derivativeL2Linear I a b hχ ha hb v σ‖ =
      (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ σ) y v)
        2 volume).toReal := by
  simp only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]

variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The value producer has exactly the L2 seminorm of its actual coordinates. -/
theorem norm_smoothChartL2 (g : SmoothRiemannianMetric I M)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (ψ : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothChartL2 I g a b hχ ha hb ψ‖ =
      (eLpNorm (chartCoordinatesLinear I a b χ (toSection I _ ψ)) 2 volume).toReal := by
  simp only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]

end IndexTheory.Index.HermitianSectionH1
