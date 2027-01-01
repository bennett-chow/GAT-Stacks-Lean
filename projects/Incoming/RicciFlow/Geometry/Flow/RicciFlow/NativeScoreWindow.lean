/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScoreLimit

/-! # Weighted cutoffs on every proper row -/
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

/-- Read off a proper clock as the terminal slice of a closed Fisher
window. This conclusion is pointwise in time, including the cutoffs. -/
def nativeScoreWindowContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T B K m : ℝ) (ρ : ℝ → Sc), nativeFisherFamily S a T B K m ρ →
    ∀ t ∈ Ioo a T,
      let g := S.family.metric t
      let μ := riemannianVolumeMeasure II M g
      (∀ x, 0 < ρ t x) ∧ hasRowCutoffs g (ρ t) ∧ Integrable (ρ t) μ ∧
      Integrable (fun x => ρ t x * Real.log (ρ t x)) μ

/-- The cutoff assertion of the Fisher estimate includes reverse time zero.
Choose the earlier endpoint after the clock has been fixed. -/
theorem native_score_window {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeScoreWindowContract S := by
  intro a T B K m ρ hf t ht
  obtain ⟨s, ha, hs⟩ := exists_between ht.1
  have hw := ((hf.2.2 s t ha hs ht.2).2.1 0
    (left_mem_Icc.mpr (sub_nonneg.mpr hs.le)))
  simp only [sub_zero] at hw
  exact ⟨fun x => ((hf.2.1 t ht).2 x).1.1, hw.2.2, hw.1, hw.2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
