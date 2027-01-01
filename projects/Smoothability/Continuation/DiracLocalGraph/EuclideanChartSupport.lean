import Continuation.DiracFirstJet.Donor.ChartCoefficients
import Continuation.DiracSecondCoordinate.Donor.ModelBundleTest

/-! Support transport through the unchanged original model-to-Euclidean equivalence. -/
noncomputable section
namespace IndexTheory.Index.Spin4.LocalGraph4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart ChartCoefficients4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {F : Type*} [Zero F]

/-- Precomposition with the original Euclidean equivalence retains the actual support. -/
theorem model_tsupport_subset (ψ : EuStd → F) :
    tsupport (ψ ∘ (toEuclidean : E4 ≃L[ℝ] EuStd)) ⊆
      toEuclidean ⁻¹' tsupport ψ := by
  apply closure_minimal
  · intro z hz
    exact subset_tsupport ψ hz
  · exact (isClosed_tsupport ψ).preimage toEuclidean.continuous

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (a b : M) {Ω : Set EuStd}
  (hΩ : Ω ⊆ chartCoefficientDomain (C := C) a b)
  (ψ : EuStd → F) (hψΩ : tsupport ψ ⊆ Ω)

include hΩ hψΩ in
omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The Euclidean coefficient domain supplies the original model chart target. -/
theorem model_tsupport_target :
    tsupport (ψ ∘ (toEuclidean : E4 ≃L[ℝ] EuStd)) ⊆ (extChartAt I a).target := by
  intro z hz
  have h := ((mem_chartCoefficientDomain (C := C) a b (toEuclidean z)).mp
    (hΩ (hψΩ (model_tsupport_subset ψ hz)))).1
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The original inverse-model support lies in the literal inverse Euclidean chart image. -/
theorem model_inverse_support :
    (extChartAt I a).symm '' tsupport (ψ ∘ (toEuclidean : E4 ≃L[ℝ] EuStd)) ⊆
      chartInverse (I := I) a '' tsupport ψ := by
  rintro x ⟨z, hz, rfl⟩
  refine ⟨toEuclidean z, model_tsupport_subset ψ hz, ?_⟩
  simp only [chartInverse, ContinuousLinearEquiv.symm_apply_apply]

include hΩ hψΩ in
omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The same actual coefficient domain supplies the original spin-bundle chart support. -/
theorem model_inverse_support_bundle :
    (extChartAt I a).symm '' tsupport (ψ ∘ (toEuclidean : E4 ≃L[ℝ] EuStd)) ⊆
      C.baseSet (C.indexAt b) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := model_inverse_support (I := I) a ψ hx
  exact ((mem_chartCoefficientDomain (C := C) a b y).mp (hΩ (hψΩ hy))).2

include hψΩ in
omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The given outer function is one on the original model support image. -/
theorem model_inverse_support_outer_one (η : M → ℝ)
    (hη : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1) :
    ∀ x ∈ (extChartAt I a).symm '' tsupport (ψ ∘ (toEuclidean : E4 ≃L[ℝ] EuStd)),
      η x = 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := model_inverse_support (I := I) a ψ hx
  exact hη y (hψΩ hy)

end IndexTheory.Index.Spin4.LocalGraph4
