/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanFlux
import RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenCutSequence

/-! # Simultaneous terminal smoothing against all physical metrics -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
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

/-- Smooth the terminal test once. The approximant is chosen before
the ambient source metric and its comparison coefficient. -/
def nativeCommonSlopeContract (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric II W) : Prop :=
  ∀ (f : M → ℝ), (∀ x y : W, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
    ∀ K : Set M, IsCompact K → K ⊆ (W : Set M) →
      ∀ δ : ℝ, 0 < δ → ∃ v : Sc, (∀ x ∈ K, |v x - f x| ≤ δ) ∧
        ∀ (g : SmoothRiemannianMetric II M) (τ : M → ℝ),
          (∀ x : W, 0 ≤ τ x) →
          (∀ x : W, ∀ w : TangentSpace II x,
            h.inner x w w ≤ τ x * (g.restrictOpen W).inner x w w) →
          ∀ x ∈ K, normGradSqFun g v x ≤ (1 + (1 : ℝ)) ^ 2 * τ x

open private compact_extension square_control from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing

/-- The terminal derivative inequality applies to the gradient in
each ambient metric, since the terminal smooth function is fixed. -/
theorem native_common_slope (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric II W) : nativeCommonSlopeContract W h := by
  intro f hf K hk hw δ hd
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨u, hu, ha, hb⟩ := native_sharp_smoothing h (fun x => f x) hf
    (1 / 2) (by constructor <;> norm_num) δ hd
  obtain ⟨v, hv⟩ := compact_extension W K hk hw u hu
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    let y : W := ⟨x, hw hx⟩
    have he : v x = u y := (hv y hx).self_of_nhds
    rw [he]
    exact ha y
  intro g τ ht hc x hx
  let y : W := ⟨x, hw hx⟩
  let w : TangentSpace II y := gradFun g v x
  have hm : mvfderiv II u y w = normGradSqFun g v x := by
    rw [← DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually w (hv y hx),
      mvfderiv_restrictOpen W v y w (v.contMDiff.mdifferentiable (by simp) x)]
    exact (inner_gradFun g v x w).symm
  have he := hb y w
  rw [hm] at he
  exact square_control (normGradSqFun_nonneg g v x) (metric_inner_self_nonneg h y w)
    (ht y) (hc y w) (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))

end DifferentialGeometry.PDE.RicciFlow
end
