import Continuation.SpinCCompatibility.Donor.DiracChartCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem mvfderivWithin_model_apply_eq_fderivWithin
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {s : Set E} {x : E}
    (v : TangentSpace 𝓘(𝕜, E) x) :
    mvfderivWithin 𝓘(𝕜, E) f s x v =
      fderivWithin 𝕜 f s x
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E)) x v) := by
  rw [mvfderivWithin_eq_fderivWithin]
  rfl

theorem mvfderiv_model_apply_eq_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} (v : TangentSpace 𝓘(𝕜, E) x) :
    mvfderiv 𝓘(𝕜, E) f x v =
      fderiv 𝕜 f x
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E)) x v) := by
  rw [← mvfderivWithin_univ, mvfderivWithin_model_apply_eq_fderivWithin,
    fderivWithin_univ]

end DifferentialGeometry

namespace IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless]

def frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y) (z : E) : E :=
  chartESectionRepr (I := I) a X ((extChartAt I a).symm z)

theorem mfderiv_inverseChart_frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y)
    {z : E} (hz : z ∈ (extChartAt I a).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm
        (frameChartDirection a X z)) = X ((extChartAt I a).symm z) := by
  have hsrc : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := a) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hBA
  simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply, frameChartDirection,
    chartESectionRepr, TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
  exact DFunLike.congr_fun hBA (X ((extChartAt I a).symm z))

end IndexTheory.Index

namespace IndexTheory.Index.Spin4.BundleSquareTransport4
open DifferentialGeometry DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_inverseChart_apply (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {s : M → F}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s ((extChartAt I a).symm z)) (X : E) :
    fderiv ℝ (s ∘ (extChartAt I a).symm) z X =
      mvfderiv I s ((extChartAt I a).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm X)) := by
  have hf := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hs hf
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm X)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end IndexTheory.Index.Spin4.BundleSquareTransport4
end
