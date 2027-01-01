/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Constant
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InvariantJets
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.Inverse

/-! # The exact elliptic equation of the covariant metric in an actual Einstein harmonic chart -/

noncomputable section
open Set Metric Manifold Bundle
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n

def einsteinMetricSource (c : ℝ) (Q A : MatrixField n) (Γ : ConnectionField n) : MatrixField n :=
  fun i j x => -(∑ b, (∑ a, (Q i a x * (2 * inverseHessianPairing A Γ a b x +
    2 * (c * A a b x)) + 2 * parameterGradientPair A (Q i a) (A a b) x)) * Q b j x)

variable {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {c : ℝ}
local notation "U" => ball (0 : E) r

def IsChart.covariant (h : IsChart g o r φ) (i j : Idx) (x : E) :=
  parameterScalar (h.metricEntry i j) x

theorem IsChart.partial_principal (h : IsChart g o r φ) {x : E} (hx : x ∈ U) (v i j : Idx) :
    partialDeriv v (h.principal i j) x = -(∑ a, ∑ b, h.principal i a x *
      partialDeriv v (h.covariant a b) x * h.principal b j x) := by
  apply partialDeriv_inverse_entries isOpen_ball
    (fun i j =>
      (contDiffOn_parameterScalar (h.contMDiff_metricEntry i j)).differentiableOn (by simp))
    (fun i j =>
      (contDiffOn_parameterScalar (h.contMDiff_inverseEntry i j)).differentiableOn (by simp))
    _ hx
  intro y hy
  let z : coordinateBall n r := ⟨y, hy⟩
  change ((Matrix.of fun i j => h.covariant i j (z : E)) *
    (Matrix.of fun i j => h.principal i j (z : E)) = 1) ∧
    (Matrix.of fun i j => h.principal i j (z : E)) *
      (Matrix.of fun i j => h.covariant i j (z : E)) = 1
  simp only [IsChart.covariant, IsChart.principal, parameterScalar_apply]
  exact h.entries_inverse z

theorem IsChart.gradientPair_parameterScalars (h : IsChart g o r φ)
    (f k : coordinateBall n r → ℝ) (z : coordinateBall n r) :
    h.coordinateMetric.inner z (gradFun h.coordinateMetric f z) (gradFun h.coordinateMetric k z) =
      parameterGradientPair h.principal (parameterScalar f) (parameterScalar k) z := by
  rw [inner_gradFun_eq_chartInvGram_sum h.coordinateMetric z _ _
    (FiberBundle.mem_baseSet_trivializationAt' z)
    (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
      (mem_extChartAt_target z))]
  change (∑ i, ∑ j, chartInvGramMatrix h.coordinateMetric z z i j *
    partialDeriv i (scalarOnE (I := 𝓡 n) z f) (z : E) *
    partialDeriv j (scalarOnE (I := 𝓡 n) z k) (z : E)) = _
  simp only [h.chartInvGramMatrix_eq_inverseEntry, fun i => partialDeriv_eqOn
    (scalarOnE_eq_parameterScalar z f) i z.property, fun j => partialDeriv_eqOn
    (scalarOnE_eq_parameterScalar z k) j z.property, parameterGradientPair, IsChart.principal,
    parameterScalar_apply]

variable [NeZero (Module.finrank ℝ (Coordinates n))] [SigmaCompactSpace M]

theorem IsChart.laplacian_inverseEntry_of_einstein (h : IsChart g o r φ)
    (hE : HasEinsteinConstantOn g (φ '' U) c) (z : coordinateBall n r) (i j : Idx) :
    laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric (h.inverseEntry i j) z =
      2 * inverseHessianPairing h.principal h.parameterConnection i j z +
      2 * (c * h.principal i j z) := by
  have he := laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic h.coordinateMetric isOpen_univ
    (contMDiff_linearCoordinate i).contMDiffOn (contMDiff_linearCoordinate j).contMDiffOn
    (fun y _ => h.harmonic_linearCoordinate i y) (fun y _ => h.harmonic_linearCoordinate j y)
    (mem_univ z)
  change laplacian _ _ (h.inverseEntry i j) z = _ at he
  rw [he, h.inner_hess_linearCoordinate, h.ricci_param, hE _ ⟨(z : E), z.property, rfl⟩,
    ← h.coordinateMetric_inner z (gradFun h.coordinateMetric (linearCoordinate i) z)
      (gradFun h.coordinateMetric (linearCoordinate j) z)]
  change _ = _ + 2 * (c * parameterScalar (h.inverseEntry i j) (z : E))
  rw [parameterScalar_apply]
  rfl

theorem IsChart.elliptic_covariant_of_einstein (h : IsChart g o r φ)
    (hE : HasEinsteinConstantOn g (φ '' U) c) {x : E} (hx : x ∈ U) (i j : Idx) :
    ∑ a, ∑ b, h.principal a b x * partialDeriv a (partialDeriv b (h.covariant i j)) x =
      einsteinMetricSource c h.covariant h.principal h.parameterConnection i j x := by
  let z : coordinateBall n r := ⟨x, hx⟩
  have hh := h.laplacian_eq_inverse_second_partials z (h.contMDiff_metricEntry i j)
  have he := laplacian_inverse_entries h.coordinateMetric h.metricEntry h.inverseEntry
    h.contMDiff_metricEntry h.contMDiff_inverseEntry h.entries_inverse z i j
  rw [he] at hh
  simp only [h.laplacian_inverseEntry_of_einstein hE, h.gradientPair_parameterScalars] at hh
  change (∑ a, ∑ b, h.principal a b (z : E) *
    partialDeriv a (partialDeriv b (h.covariant i j)) (z : E)) =
    einsteinMetricSource c h.covariant h.principal h.parameterConnection i j (z : E)
  simp only [einsteinMetricSource, IsChart.covariant, IsChart.principal, parameterScalar_apply]
  simp only [IsChart.principal, parameterScalar_apply] at hh
  exact hh.symm

end DifferentialGeometry.HarmonicRadius
