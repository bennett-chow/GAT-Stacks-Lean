/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxIntegration

/-! # Spatial integrability of the adjoint energy on physical slices -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Spatial integrability for the very field in the endpoint action. -/
def nativeAdjointEnergySlices (g : ℝ → Met) (ρ : ℝ → Sc) (b c : ℝ)
    (W : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  let X := fun s x => (ρ s x)⁻¹ • W (c - s) x
  ∀ᵐ s ∂volume.restrict (Ioo b c), Integrable (fun x =>
    ρ s x * ambientGradientSquare (g s) (X s) x) (riemannianVolumeMeasure I M (g s))

/-- Reflect the reverse-time spatial estimate before any scalar test is chosen. -/
def nativeAdjointSlicesContract (g : ℝ → Met) : Prop :=
  ∀ (ρ : ℝ → Sc) (b c : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x),
    let X := fun r x => (ρ (c - r) x)⁻¹ • W r x
    (∀ᵐ r ∂timeMeasure (c - b), Integrable (fun x =>
      ρ (c - r) x * ambientGradientSquare (g (c - r)) (X r) x)
      (riemannianVolumeMeasure I M (g (c - r)))) → nativeAdjointEnergySlices g ρ b c W

omit [I.Boundaryless] in
/-- Reflect the full-measure set under the same affine lag change. -/
theorem native_adjoint_slices (g : ℝ → Met) : nativeAdjointSlicesContract g := by
  intro ρ b c W X h
  have hr := (ae_restrict_iff' measurableSet_Icc).mp h
  have ht := (volume.measurePreserving_sub_left c).quasiMeasurePreserving.ae hr
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ht] with t ht
  intro htc
  have hx := ht ⟨sub_nonneg.mpr htc.2.le, sub_le_sub_left htc.1.le c⟩
  simpa only [X, sub_sub_cancel] using hx

end DifferentialGeometry.PDE.RicciFlow
end
