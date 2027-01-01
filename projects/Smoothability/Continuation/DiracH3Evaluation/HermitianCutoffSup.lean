import Continuation.DiracH3Evaluation.OrderedThirdSup
import Continuation.DiracH3Completion.ThirdCoordinate
import Continuation.DiracSecondCoordinate.Donor.CompactChartImage

/-! Original arbitrary-cutoff chart coordinates are bounded pointwise by their
actual ordered third L2 derivatives. Selected fixed-donor proof with receiving imports. -/
noncomputable section
namespace IndexTheory.Index.HermitianH3DefiningSup
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH3 OrderedThirdMorrey
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

local notation "dirs" => (fun i : Fin (Module.finrank ℝ E) => EuclideanSpace.single i (1 : ℝ))

/-- Generic genuine ordered third cutoff coordinates control the pointwise chart norm. -/
theorem exists_cutoff_sup_le_third_jets (hd : Module.finrank ℝ E = 4)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ContMDiffSection I F ∞ V), ∀ x,
      ‖chartCoordinatesLinear I a b χ s x‖ ≤
        A * ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ‖thirdDerivativeL2Linear I a b hχ ha hb (dirs k) (dirs i) (dirs j) s‖ := by
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ
  have hk : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  have hK : IsCompact K := by
    have hh := (image_extChartAt_compact_subset_target_of_subset (I := I) hk ha).1
    simpa only [K, Set.image_image] using hh.image toEuclidean.continuous
  obtain ⟨A,hA,hAll⟩ := exists_uniform_sup_le_ordered_third_L2 hd K hK F
  refine ⟨A,hA,fun s => ?_⟩
  exact hAll (chartCoordinatesLinear I a b χ s)
    (chartCoordinates_contDiff I a b hχ ha hb s)
    (pushed_tsupport_subset I a hk ha (cutoffCoordinates_tsupport I b χ s))
    (fun i j k => thirdDerivativeCoordinates_memLp I a b hχ ha hb s (dirs k) (dirs i) (dirs j))

end IndexTheory.Index.HermitianH3DefiningSup
