/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyFlux
import OriginalEntropyBisectionSources

/-! # The integrated compact flux of the actual entropy tensor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The density is inside the differentiated compact multiplier.
The two functions entering the Hessian contraction are independent. -/
def nativeCompactEntropyFluxContract (g : SmoothRiemannianMetric II M) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ χ v w : Sc) (q : ℝ), HasCompactSupport χ →
    let B := nativeEntropyForm g v q
    let h := ρ * χ
    let D := fun x => gradFun g w x
    let F := fun x => g.inner x (raised g B x (D x)) (gradFun g h x) +
      h x * (tensorDiv g B x (D x) + tensorPair g B (hessFun g w) x)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0

open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

/-- Differentiate the product of the original density and cutoff
inside the flux identity. No support condition on the scalar paths. -/
theorem native_compact_entropy_flux (g : SmoothRiemannianMetric II M) :
    nativeCompactEntropyFluxContract g := by
  unfold nativeCompactEntropyFluxContract
  intro μ ρ χ v w q hχ B h D F
  obtain ⟨V, hV, hd⟩ := (native_entropy_flux g v q).2.2.2 w
  have hc : HasCompactSupport h :=
    show HasCompactSupport (fun x => ρ x * χ x) from hχ.mul_left
  obtain ⟨hp, hi, he⟩ := compact_scalar_green g V h hc
  have hf : F = fun x => g.inner x (V x) (gradFun g h x) + h x * divergenceG g V x := by
    funext x
    rw [hV, hd]
  rw [hf]
  refine ⟨hp.add hi, ?_⟩
  rw [integral_add hp hi, he, neg_add_cancel]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_entropy_flux))

end DifferentialGeometry.PDE.RicciFlow
end
