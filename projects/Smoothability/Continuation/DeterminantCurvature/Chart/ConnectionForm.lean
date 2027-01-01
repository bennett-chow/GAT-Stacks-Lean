import Continuation.DeterminantCurvature.Chart.LocalCurvature
import Continuation.DeterminantCurvature.Chart.ConnectionFormSmoothness

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

namespace IndexTheory.Index

noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

/-- The genuine connection form transported along a local parametrization.
The differential in the base direction is included explicitly. -/
def chartConnectionForm (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x : V) : V →L[ℝ] F →L[ℝ] F :=
  (cov.connectionForm e (f x)).comp ((mfderiv 𝓘(ℝ, V) I f x).comp
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm.toContinuousLinearMap)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_parametrizedTangent
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (X : V) :
    ContMDiffAt 𝓘(ℝ, V) I.tangent ∞
      (fun y => (⟨f y, mfderiv 𝓘(ℝ, V) I f y
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) y).symm X)⟩ : TangentBundle I M)) x := by
  have hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y : V => (⟨y, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) y).symm X⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf

/-- Local smoothness of actual chart coefficients, with no global smoothness
or global-chart-extension hypothesis on the parametrization. -/
theorem contDiffAt_chartConnectionForm
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (chartConnectionForm cov e f) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hA := (cov.contMDiffOn_connectionForm hcov e).contMDiffAt
    ((e.open_baseSet.preimage
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))).mem_nhds
        (show (⟨f x, mfderiv 𝓘(ℝ, V) I f x
          ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, V)) x).symm X)⟩ : TangentBundle I M) ∈
              TotalSpace.proj ⁻¹' e.baseSet from hx))
  exact hA.comp x (contMDiffAt_parametrizedTangent hf X)

end
end IndexTheory.Index
