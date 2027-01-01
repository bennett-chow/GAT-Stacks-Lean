/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalUpper

/-! # Convergent majorants at regular pairs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Supply the distance hypotheses for completed scalar rows without
assuming convergence of the proper distances. -/
def nativeIntrinsicMajorantContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit S T W h →
    ∀ (x y : W) (d : ℝ), 0 ≤ d → riemannianEDistOf h x y ≤ ENNReal.ofReal d →
    ∃ l : ℝ → ℝ, Tendsto l (𝓝[<] T) (𝓝 d) ∧ ∀ᶠ t in 𝓝[<] T,
      0 ≤ l t ∧ riemannianEDistOf (S.family.metric t) x.val y.val ≤ ENNReal.ofReal (l t)

/-- Truncate the proper real distance from below at the fixed comparison
distance. One strict upper radius also ensures eventual finiteness. -/
theorem native_intrinsic_majorant {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeIntrinsicMajorantContract S := by
  intro T W h hm x y d hd hxy
  let e := fun t => riemannianEDistOf (S.family.metric t) x.val y.val
  have hu (r : ℝ) (hr : d < r) : ∀ᶠ t in 𝓝[<] T, e t < ENNReal.ofReal r :=
    (native_terminal_upper S T W h hm).2 x y r
      (hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hr)).mpr hr))
  refine ⟨fun t => max d (e t).toReal, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun r hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left _ _)
  · intro r hr
    exact (hu r hr).mono fun _ ht => max_lt hr (ENNReal.toReal_lt_of_lt_ofReal ht)
  filter_upwards [hu (d + 1) (lt_add_one d)] with t ht
  exact ⟨hd.trans (le_max_left _ _), (ENNReal.ofReal_toReal (ne_top_of_lt ht)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end DifferentialGeometry.PDE.RicciFlow
end
