/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletBianchi
import OriginalDirichletActionSources

/-! # Estimating the Ricci-flow variation of the Dirichlet energy -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The two functions may be chosen independently in smooth approximation.
Taking ψ = v gives the geometric variation of the Dirichlet energy. -/
def nativeDirichletVariationContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g →
  ∀ (ρ ψ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a B : ℝ),
    IsCompact (domain ρ a) → RegularLevel (E := E) ρ a → LeviNonnegative g ρ a →
    (∀ x, ρ x = a → ψ x = 0) → (∀ x, ρ x = a → v x = 0) →
    (∀ x ∈ domain ρ a, |ψ x| ≤ B) →
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
    let R := metricScalarAt g
    let W := fun x => 2 * ricciTensor g x (gradFun g v x) (gradFun g ψ x) -
      R x * g.inner x (gradFun g v x) (gradFun g ψ x)
    let H := fun x => rowHermitianSquare g v x (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    let Z := fun x => (ΔG g v x) ^ 2
    let C := fun x => R x ^ 2 / 2 + tensorSq g (ricciBilinear g) x
    Integrable W μ ∧ Integrable H μ ∧ Integrable Z μ ∧ Integrable C μ ∧
    2 * (∫ x, H x ∂μ) ≤ (∫ x, Z x ∂μ) ∧
    |∫ x, W x ∂μ| ≤ (∫ x, Z x ∂μ) + B ^ 2 * ∫ x, C x ∂μ

/-- The trace of ψ removes the boundary flux. The trace of v and the Levi
condition give the sharp half factor needed for the integrated estimate. -/
theorem native_dirichlet_variation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeDirichletVariationContract g := by
  intro hg ρ ψ v a B hc hr hl hp hv hb μ R W H Z C
  obtain ⟨hw, _, he⟩ := native_dirichlet_bianchi g hg ρ ψ v a hc hr hp
  obtain ⟨hh, hz, hk, hs, hf⟩ := native_dirichlet_curvature g hg ρ v a hc hr hl hv
  refine ⟨hw, hh, hz, hk, hs, ?_⟩
  rw [he]
  exact (abs_integral_le_integral_abs).trans (hf ψ B ψ.contMDiff.continuous.measurable hb).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_variation))

end DifferentialGeometry.PDE.RicciFlow
end
