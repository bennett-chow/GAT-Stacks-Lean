/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactWell

/-! # A single physical volume ceiling through terminal time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

/-- One proper finite measure controls the late physical volumes. -/
def nativeLateVolumeContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B : ℝ, a < T → 0 ≤ B → Ico a T ⊆ D.regular →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    IsFiniteMeasure (μ a) →
    ∃ V : ℝ, ∀ᶠ t in 𝓝[<] T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V

open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-- Domination by the earlier physical measure persists through every proper time. -/
theorem native_late_volume {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLateVolumeContract S := by
  intro hS a T B ha hB hr hR μ hμ
  let Ω := ENNReal.ofReal (Real.exp (B * (T - a))) • μ a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨Ω.real univ, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hdom : μ t ≤ Ω := regular_volume_bound S hS hB hr hR ht
  exact ⟨isFiniteMeasure_of_le Ω hdom, ENNReal.toReal_mono (measure_ne_top Ω _) (hdom _)⟩

end DifferentialGeometry.PDE.RicciFlow
end
