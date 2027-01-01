/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiffMap
import DifferentialGeometry.Geometry.Connection.ChartBridge.TensorDerivative
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import DifferentialGeometry.Tensor.Coordinates.Field

/-!
# Coordinate recurrence for scalar covariant derivatives

A smooth scalar function is inserted into the pinned tensor library as a genuine rank-zero
tensor field. Its iterated covariant derivatives for a fixed smooth Riemannian metric obey the
coordinate recurrence proved here. These identities are a prerequisite for comparing the
compact-chart smooth seminorms with covariant-derivative seminorms; that comparison is not
asserted in this module.
-/

noncomputable section
open Set ChartedSpace IsManifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace SmoothScalarCovariantDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)

/-- Components of the actual iterated covariant derivative of a scalar smooth function,
computed in the coordinate frame of a fixed chart. -/
def chartComponent (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℕ) (f : C^∞⟮I, M; ℝ⟯) (y : E) (slots : Fin (0 + r) → CoordinateIdx (𝕜 := ℝ) E) : ℝ :=
  iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) r ((extChartAt I p).symm y)
    (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))

omit [I.Boundaryless] in
/-- Each component of a scalar covariant derivative is smooth on the chart target. -/
theorem contDiffOn_chartComponent (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    (f : C^∞⟮I, M; ℝ⟯) {W : Set E} (hW : W ⊆ (extChartAt I p).target)
    (slots : Fin (0 + r) → CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (fun y => chartComponent g p r f y slots) W := by
  exact tensor_field_chart_components_contDiffOn _ p hW slots

/-- The coordinate formula for the next covariant derivative: differentiate each component
and subtract one Christoffel correction for every covariant tensor slot. -/
theorem chartComponent_succ (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    (f : C^∞⟮I, M; ℝ⟯) {y : E} (hy : y ∈ (extChartAt I p).target)
    (slots : Fin (0 + (r + 1)) → CoordinateIdx (𝕜 := ℝ) E) :
    chartComponent g p (r + 1) f y slots =
      fderiv ℝ (fun z => chartComponent g p r f z (Fin.tail slots)) y
        (chartModelBasis E (slots 0)) -
      ∑ d : Fin (0 + r), ∑ k : CoordinateIdx (𝕜 := ℝ) E,
        chartChristoffel (I := I) g p (slots 0) (Fin.tail slots d) k y *
        chartComponent g p r f y (Function.update (Fin.tail slots) d k) := by
  let x := (extChartAt I p).symm y
  have hx : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
      ((extChartAt I p).map_target hy)
  have h := totalNabla0S_chartComponent g _ _
    (iterCov_realizes g (Tensor0SField.fromScalarField ∞ f f.contMDiff) r)
    p hx (slots 0) (Fin.tail slots)
  rw [(extChartAt I p).right_inv hy] at h
  have hslots : (Fin.cons (chartBasisVecFiber (I := I) p (slots 0) x)
      (fun j => chartBasisVecFiber (I := I) p (Fin.tail slots j) x) :
        Fin ((0 + r) + 1) → TangentSpace I x) =
      (fun j => chartBasisVecFiber (I := I) p (slots j) x) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  exact (congrArg (fun w => iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff)
    (r + 1) x w) hslots).symm.trans h

omit [I.Boundaryless] in
/-- The zeroth covariant derivative is the original scalar function in the chart. -/
@[simp]
theorem chartComponent_zero (g : SmoothRiemannianMetric I M) (p : M)
    (f : C^∞⟮I, M; ℝ⟯) (y : E) (slots : Fin (0 + 0) → CoordinateIdx (𝕜 := ℝ) E) :
    chartComponent g p 0 f y slots = f ((extChartAt I p).symm y) := by
  exact Tensor0SField.fromScalarField_apply ∞ f f.contMDiff _ _

/-- The same recurrence solved for the coordinate derivative. It is the inverse triangular
step needed to bound ordinary derivatives by covariant derivatives. -/
theorem fderiv_chartComponent (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    (f : C^∞⟮I, M; ℝ⟯) {y : E} (hy : y ∈ (extChartAt I p).target)
    (slots : Fin (0 + (r + 1)) → CoordinateIdx (𝕜 := ℝ) E) :
    fderiv ℝ (fun z => chartComponent g p r f z (Fin.tail slots)) y
        (chartModelBasis E (slots 0)) =
      chartComponent g p (r + 1) f y slots +
        ∑ d : Fin (0 + r), ∑ k : CoordinateIdx (𝕜 := ℝ) E,
          chartChristoffel (I := I) g p (slots 0) (Fin.tail slots d) k y *
          chartComponent g p r f y (Function.update (Fin.tail slots) d k) := by
  rw [chartComponent_succ g p r f hy slots]
  exact (sub_add_cancel _ _).symm

end SmoothScalarCovariantDerivatives
