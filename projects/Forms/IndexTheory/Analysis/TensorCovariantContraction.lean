import IndexTheory.Connection.CovariantTensorLaplacianBridge
import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Analysis.HomTensorL2JetBound
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Defs
import IndexTheory.Analysis.SmoothFormAlternatingL2

/-! # Covariant tensor contraction and connection Laplacians

The contraction uses the existing tensor operation, rather than a second definition
of covariant differentiation. The raw-Laplacian bridge is degree-independent.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable [T2Space M]

/-- Contraction in the first covariant slot with a smooth vector field. -/
def contractCovariantHomField (r s : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    HomTensorRSField (E := E) (M := M) r (s + 1) s I where
  toFun x := contractCovariant r s x (X x)
  contMDiff_toFun := by
    apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := TensorRSModel r (s + 1) ℝ E)
      (V₁ := fun x => TensorRSSpace r (s + 1) I x)
      (F₂ := TensorRSModel r s ℝ E)
      (V₂ := fun x => TensorRSSpace r s I x)
      (φ := fun x => contractCovariant r s x (X x))
    intro α
    exact (contractCovariantField (𝕜 := ℝ) (E := E) (I := I) (M := M)
      (n := ∞) r s α X).contMDiff

variable [I.Boundaryless]

/-- Contracting the canonical covariant gradient gives the original derivative. -/
theorem contractCovariant_covGrad (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) (v : TangentSpace I x) :
    contractCovariant r s x v ((covGrad g r s S).toSection x) =
      tensorCovDerivAt g r s S x (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
  apply tensorRSSpace_ext r s x
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad g r s S).toSection x) D)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m) = _
  rw [covGrad_toSection_apply_eval]
  simp only [Fin.cons_zero, Matrix.vecTail]
  congr 1

variable [CompactSpace M]

omit [T2Space M] [I.Boundaryless] in
private theorem smoothFormToTensor_section_eq (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

variable [NeZero (Module.finrank ℝ E)]

/-- The tensor and alternating connection Laplacians agree under the canonical inclusion. -/
theorem rawTensorConnLapSmooth_smoothFormToTensor_apply
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    (rawTensorConnLapSmooth g 0 k (smoothFormToTensor g α)).toSection x =
      Tensor0SSpace.toRS0
        ((rawBundleConnLap g ((LeviCivita g).alternating k) (fun y => α y) x).toContinuousMultilinearMap) := by
  rw [rawTensorConnLapSmooth_toSection_apply, smoothFormToTensor_section_eq,
    rawTensorConnLap_toRS0_eq_roughLap0SField,
    ← rawBundleConnLap_multilinear_eq_roughLap0SField]
  exact congrArg Tensor0SSpace.toRS0
    (rawBundleConnLap_alternating_toContinuousMultilinearMap g (LeviCivita g) k α x).symm

end IndexTheory.Analysis
