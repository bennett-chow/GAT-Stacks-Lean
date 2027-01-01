/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNormalParameters
import OriginalWellLaplacianSources

/-! # A fixed reference chart for the moving metric -/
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

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- At a regular pole choose the reference clock and the chart before
varying the later time. The domain may depend on the regular pole. -/
def nativeLateParametersContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit S T W h →
    ∀ p ∈ W, let g := S.family.metric
    ∃ (b : ℝ) (K : Set M) (κ : PartialDiffeomorph II II E M ∞) (Ω : Set E),
      b < T ∧ K ∈ 𝓝 p ∧ 0 ∈ κ.source ∧ κ 0 = p ∧ Ω ∈ 𝓝 (0 : E) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (f : Sc),
        (∀ᶠ x in 𝓝 p, f x = toEuclidean (κ.symm x) i) →
        f p = 0 ∧ normGradSqFun (g b) f p = 1) ∧
      (∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ v : TangentSpace II x,
        (g b).inner x v v ≤ 3 * (g t).inner x v v) ∧
      ∀ᶠ t in 𝓝[<] T, ∀ u ∈ Ω,
        paramDensity (g t) κ u ≤ nativeGramCeiling (Module.finrank ℝ E)

omit [SigmaCompactSpace M] in
/-- The chart for the Jacobian also supplies the inverse coordinate tests. -/
theorem native_late_parameters {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLateParametersContract S := by
  intro T W h hm p hp g
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  obtain ⟨K, hk, hi, hs⟩ := exists_compact_subset W.isOpen hp
  have hn := mem_interior_iff_mem_nhds.mp hi
  have he := native_late_gram S T W h hm p K hk hn hs
  obtain ⟨b, ⟨hb, hd⟩, hbt⟩ := (he.and self_mem_nhdsWithin).exists
  obtain ⟨κ, hκ, h0, ho, hf⟩ := native_normal_parameters (g b) p
  obtain ⟨Ω, hΩ, hj⟩ := hd κ hκ h0 (fun i => (ho i i).trans (ite_eq_left rfl))
  exact ⟨b, K, κ, Ω, hbt, hn, hκ, h0, hΩ, hf, hb, hj⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_late_parameters))

end DifferentialGeometry.PDE.RicciFlow
end
