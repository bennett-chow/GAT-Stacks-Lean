import IndexTheory.Tensor.RadialPrimitiveForm
import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.TopFormDensity

/-! # Exactness of positive-degree top forms on Euclidean space -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff
open DifferentialGeometry
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Every smooth top form on a positive-dimensional Euclidean space has a
smooth primitive. It is constructed by integration along radial segments. -/
theorem exists_primitive_topForm (hdim : finrank ℝ E = n+1)
    (β : DifferentialForm 𝓘(ℝ,E) E (n+1)) :
    ∃ α : DifferentialForm 𝓘(ℝ,E) E n, DifferentialForm.exteriorDerivative α = β := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
  let b : OrthonormalBasis (Fin (n+1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let o := ManifoldOrientation.modelSpace b.toBasis.orientation hdim
  let f := topFormDensity euclideanMetric o β
  have hf : ContDiff ℝ ∞ (f : E → ℝ) := f.contMDiff.contDiff
  refine ⟨DifferentialForm.radialPrimitive b.toBasis.continuousDet f hf, ?_⟩
  rw [DifferentialForm.exteriorDerivative_radialPrimitive hdim]
  apply ContMDiffSection.ext
  intro x
  change f x • b.toBasis.continuousDet = β x
  have hv : metricVolumeFormAt euclideanMetric o x = b.toBasis.continuousDet := by
    have h := congrArg (fun η : DifferentialForm 𝓘(ℝ,E) E (n+1) => η x)
      (metricVolumeForm_euclidean b)
    simpa only [metricVolumeForm_apply,DifferentialForm.constant_apply] using h
  rw [← hv]
  exact (eq_topFormDensity_smul euclideanMetric o β x).symm

end IndexTheory
