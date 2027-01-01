/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedCoordinateJets
import RicciFlow.Pseudolocality.Compactness.PointedCoordinateBounds
import RicciFlow.Analysis.Parabolic.LocalCylinder.CoefficientFirstBounds

/-! # Common actual backward Euclidean bounds for the original pointed maps -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace ClosedPointedFlowLimit

/-- Actual backward Euclidean principal coefficients and volume densities have
common eventual positive bounds on compact chart sets, with the original tail. -/
theorem exists_eventual_backward_euclidean_bounds
    (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) (p : L.domain k)
    {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T)
    {K : Set (Ec (E := E))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    ∃ ell δ : ℝ, 0 < ell ∧ 0 < δ ∧
      (∀ t ∈ Icc 0 σ, ∀ y ∈ K,
        δ ≤ chartDensityOnE ((L.flow (-t)).restrictOpen (L.domain k)) p
          ((toEuclidean (E := E)).symm y)) ∧
      ∀ᶠ n in atTop, L.tail k ≤ n ∧ ∀ t ∈ Icc 0 σ, ∀ y ∈ K,
        (Matrix.of (fun i j => parabolicChartPrincipalCoefficient
          (fun s => L.localMetric k n (-s)) p i j (parabolicPoint t y))).IsHermitian ∧
        (∀ z : Fin (Module.finrank ℝ E) → ℝ,
          ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j,
            parabolicChartPrincipalCoefficient (fun s => L.localMetric k n (-s)) p i j
              (parabolicPoint t y) * z i * z j) ∧
        δ ≤ chartDensityOnE (L.localMetric k n (-t)) p ((toEuclidean (E := E)).symm y) := by
  have hK' := hK.image (toEuclidean (E := E)).symm.continuous
  have hKt' : (toEuclidean (E := E)).symm '' K ⊆ (extChartAt I p).target := by
    rintro y ⟨x, hx, rfl⟩
    exact hKt hx
  obtain ⟨ell, δ, hell, hδ, N, htail, hlim, hN⟩ :=
    L.exists_eventual_coordinate_bounds k p (by linarith : -T < -σ)
      (by linarith : -σ < 0) hK' hKt'
  have ht' (t : ℝ) (ht : t ∈ Icc 0 σ) : -t ∈ Icc (-σ) 0 := by
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ell, δ, hell, hδ, ?_, ?_⟩
  · intro t ht y hy
    exact hlim (-t) (ht' t ht) _ ⟨y, hy, rfl⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    have htailn := htail.trans hn
    refine ⟨htailn, fun t ht y hy => ?_⟩
    have hh := hN n hn htailn (-t) (ht' t ht) _ ⟨y, hy, rfl⟩
    simpa only [L.localMetric_eq_pullback k n htailn, parabolicChartPrincipalCoefficient,
      euclideanChartPoint, parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def] using hh

/-- The actual original pointed backward coefficients have one common eventual
bound for their values and first spatial derivatives on a compact working cylinder. -/
theorem exists_eventual_backward_first_coefficient_bound
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (k : ℕ) (p : L.domain k) {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJt : J ⊆ Ioo 0 σ)
    {K : Set (Ec (E := E))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    let A := fun n t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      (fun s => L.localMetric k n (-s)) p i j (parabolicPoint t y))
    let drift := fun n t y => ∑ i, parabolicChartDriftCoefficient
      (fun s => L.localMetric k n (-s)) p i (parabolicPoint t y) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    let potential := fun n t y => parabolicChartPotentialCoefficient (I := I)
      (fun s x => -metricScalarAt (L.localMetric k n (-s)) x) p (parabolicPoint t y)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ J, ∀ x ∈ K,
      (∀ i j, |A n t x i j| ≤ C) ∧ ‖drift n t x‖ ≤ C ∧
      (∀ i j, ‖fderiv ℝ (fun y => A n t y i j) x‖ ≤ C) ∧
      ‖fderiv ℝ (drift n t) x‖ ≤ C ∧ ‖fderiv ℝ (potential n t) x‖ ≤ C ∧
      |potential n t x| ≤ C := by
  dsimp only
  have hs := (L.backward_coordinate_coefficients_contDiffOn hg k p hσ hσT
    (hJt.trans Ioo_subset_Icc_self)).2
  have hj := L.backward_coordinate_coefficients_mixed_jets hg k p hσ hσT hJ hJc hJt hK hKt
  exact exists_eventual_first_coefficient_bound hJ hJc
    ((isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous)
    hK hKt _
    (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      (fun s => (L.flow (-s)).restrictOpen (L.domain k)) p i j (parabolicPoint t y))) _
    (fun t y => ∑ i, parabolicChartDriftCoefficient
      (fun s => (L.flow (-s)).restrictOpen (L.domain k)) p i (parabolicPoint t y) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) _
    (fun t y => parabolicChartPotentialCoefficient (I := I)
      (fun s x => -metricScalarAt ((L.flow (-s)).restrictOpen (L.domain k)) x)
        p (parabolicPoint t y)) hs.1 hs.2.1 hs.2.2
    (fun i j q r => (hj q r).1 i j) (fun q r => (hj q r).2.1) (fun q r => (hj q r).2.2)

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
